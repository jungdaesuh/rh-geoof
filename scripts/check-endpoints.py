#!/usr/bin/env python3
"""Build an isolated canonical challenge, and check five endpoints using the historical direct entry point.
Requires caller-built pinned tools and compiled dependencies; fetches nothing.
Use --validate-only to check inputs without compiling or replaying the proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CHALLENGE = ROOT / 'checks/challenge'


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(source, *args):
    return subprocess.check_output(['git', '-C', str(source), *args], text=True).strip()


def source_identity(source, pin):
    require(git(source, 'rev-parse', 'HEAD') == pin['commit'], 'Wrong source revision: ' + str(source))
    changed = subprocess.run(['git', '-C', str(source), 'diff', '--quiet', 'HEAD', '--']).returncode
    require(changed == 0, 'Tracked source changes: ' + str(source))
    untracked = subprocess.check_output(['git', '-C', str(source), 'ls-files', '--others', '--exclude-standard', '-z']).decode().split('\0')
    relevant = [name for name in untracked if name and
                (Path(name).suffix in {'.lean', '.c', '.h'} or Path(name).name in {'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'})]
    require(not relevant, 'Untracked build/source inputs: ' + repr(relevant))


def project_inputs(project, lock):
    project = project.resolve()
    manifest = json.loads((project / 'lake-manifest.json').read_text())
    identity = lambda data: {p['name']: (p.get('url'), p['rev'], p.get('subDir')) for p in data['packages']}
    require(identity(manifest) == identity(lock), 'Project dependencies do not match packaged original lock')
    roots, omitted = [], []
    for package in lock['packages']:
        source = project / manifest.get('packagesDir', '.lake/packages') / package['name']
        if source.exists() and (source / '.git').exists():
            require(git(source, 'rev-parse', 'HEAD') == package['rev'], 'Wrong project dependency revision: ' + package['name'])
        root = source / '.lake/build/lib/lean'
        if root.is_dir(): roots.append(root.resolve())
        else: omitted.append(package['name'])
    require(any((p / 'Mathlib.olean').is_file() for p in roots), 'Project Mathlib compiled library is missing')
    return project / '.lake/build/lib/lean', roots, omitted


def sandbox(command, env, writable):
    return ['bwrap', '--unshare-all', '--new-session', '--die-with-parent', '--clearenv',
            '--ro-bind', '/', '/', '--bind', str(writable), str(writable),
            '--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp'] + [
            part for key, value in env.items() for part in ('--setenv', key, value)] + command


def execute(command, env, output, name, timeout, stdout_path=None):
    start = time.monotonic()
    out = stdout_path or output / (name + '.log')
    err = output / (name + '.stderr') if stdout_path else subprocess.STDOUT
    with out.open('wb') as stdout:
        if isinstance(err, Path):
            with err.open('wb') as stderr:
                result = subprocess.run(sandbox(command, env, output), cwd=output,
                                        stdout=stdout, stderr=stderr, timeout=timeout)
        else:
            result = subprocess.run(sandbox(command, env, output), cwd=output,
                                    stdout=stdout, stderr=err, timeout=timeout)
    record = {'argv': command, 'exit_code': result.returncode,
              'seconds': round(time.monotonic() - start, 3), 'stdout_sha256': digest(out)}
    if isinstance(err, Path):
        record['stderr_sha256'] = digest(err)
    (output / (name + '.result.json')).write_text(json.dumps(record, indent=2) + '\n')
    require(result.returncode == 0, name + ' failed; see ' + str(out))
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checker-source', type=Path, required=True)
    parser.add_argument('--exporter-source', type=Path, required=True)
    parser.add_argument('--lean', type=Path, required=True, help='Original Lean 4.33.1 bin/lean')
    parser.add_argument('--project', type=Path, help='Replay work/project; derive solution and all built locked packages')
    parser.add_argument('--dependencies', type=Path, action='append',
                        help='Repeat for each compiled original Mathlib/package lib/lean root; exclude solution')
    parser.add_argument('--solution', type=Path, help='Merged compiled solution root containing Main.olean')
    parser.add_argument('--output', type=Path, help='New directory, outside solution and dependency trees')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--timeout', type=int, default=10800, help='Timeout in seconds per subprocess')
    parser.add_argument('--validate-only', action='store_true')
    parser.add_argument('--challenge-only', action='store_true', help='Compile and export canonical challenge; skip solution replay')
    args = parser.parse_args()
    require(args.jobs > 0 and args.timeout > 0, 'jobs and timeout must be positive')
    pins = json.loads((CHALLENGE / 'pins.json').read_text())
    checker_source, exporter_source = args.checker_source.resolve(), args.exporter_source.resolve()
    require(not (args.validate_only and args.challenge_only), 'Choose validate-only or challenge-only')
    lock = json.loads((CHALLENGE / 'dependencies.json').read_text())
    omitted = []
    if args.project:
        require(not args.solution and not args.dependencies, '--project replaces --solution and --dependencies')
        solution, dependencies, omitted = project_inputs(args.project, lock)
    else:
        require(args.dependencies, 'Use --project or provide --dependencies')
        require(args.solution or args.challenge_only, 'Use --project or provide --solution')
        solution = args.solution.resolve() if args.solution else None
        dependencies = [path.resolve() for path in args.dependencies]
    lean = args.lean.resolve()
    require(len(set(dependencies)) == len(dependencies), 'Duplicate dependency paths')
    for path in ([solution] if solution else []) + dependencies:
        require(path.is_dir() and ':' not in str(path), 'Invalid search root: ' + str(path))
    if not args.challenge_only:
        require((solution / 'Main.olean').is_file(), 'Solution Main.olean is missing')
    for path in dependencies:
        require(solution is None or (not solution.is_relative_to(path) and not path.is_relative_to(solution)),
                'Trusted dependency root overlaps solution')
        require(not (path / 'Challenge.olean').exists() and not (path / 'Statements.olean').exists(),
                'Dependency root may not supply Challenge or Statements')
    source_identity(checker_source, pins['checker'])
    source_identity(exporter_source, pins['exporter'])
    for name, expected in pins['challenge']['source_sha256'].items():
        require(digest(CHALLENGE / name) == expected, 'Changed packaged challenge source: ' + name)
    runtime = pins['solution_runtime']
    require(digest(CHALLENGE / 'dependencies.json') == runtime['original_lake_manifest_sha256'],
            'Changed original dependency revision manifest')
    require(digest(lean) == runtime['compiler_sha256'], 'Wrong original Lean executable')
    shared = lean.parent.parent / 'lib/lean/libleanshared.so'
    require(digest(shared) == runtime['shared_library_sha256'], 'Wrong original Lean runtime')
    checker = checker_source / '.lake/build/bin/con-leche'
    exporter = exporter_source / '.lake/build/bin/lean4export'
    for exe in (checker, exporter):
        require(exe.is_file() and os.access(exe, os.X_OK), 'Build executable first: ' + str(exe))
    require(shutil.which('bwrap') is not None, 'Bubblewrap (bwrap) is required')
    inputs = {'pins_sha256': digest(CHALLENGE / 'pins.json'),
              'script_sha256': digest(Path(__file__)),
              'solution_main_sha256': digest(solution / 'Main.olean') if solution and (solution / 'Main.olean').is_file() else None,
              'compiler_sha256': digest(lean), 'runtime_sha256': digest(shared),
              'checker_commit': pins['checker']['commit'], 'checker_sha256': digest(checker),
              'checker_matches_recorded_binary': digest(checker) == pins['checker']['recorded_executable_sha256'],
              'exporter_commit': pins['exporter']['commit'],
              'exporter_sha256': digest(exporter),
              'exporter_matches_recorded_binary': digest(exporter) == pins['exporter']['recorded_executable_sha256'],
              'dependency_roots': list(map(str, dependencies)), 'unbuilt_locked_packages': omitted,
              'solution': str(solution) if solution else None}
    if args.validate_only:
        print(json.dumps({'status': 'INPUT_VALIDATION_PASS', 'inputs': inputs,
                         'note': 'No compiler/export/check run; binary hashes identify caller-built tools.'}, indent=2))
        return
    require(args.output is not None, '--output is required without --validate-only')
    output = args.output.absolute()
    for path in ([solution] if solution else []) + [*dependencies, checker_source, exporter_source, ROOT]:
        require(not output.resolve().is_relative_to(path), 'Output must be outside input trees and repository')
    require(not output.exists(), 'Output directory already exists')
    output.mkdir(parents=True)
    trusted = output / 'trusted'
    trusted.mkdir()
    src = output / 'trusted-source'
    src.mkdir()
    for name in pins['challenge']['source_sha256']:
        shutil.copyfile(CHALLENGE / name, src / name)
    core = lean.parent.parent / 'lib/lean'
    trusted_path = ':'.join(map(str, [trusted, *dependencies, core]))
    solution_path = ':'.join(map(str, [solution, *dependencies, core])) if solution else None
    environment = {'HOME': '/tmp', 'PATH': str(lean.parent) + ':/usr/bin:/bin', 'LANG': 'C.UTF-8',
                   'LEAN_SYSROOT': str(lean.parent.parent),
                   'LEAN_PATH': trusted_path, 'LEAN_ABORT_ON_PANIC': '1', 'LEAN_NUM_THREADS': '1',
                   'LEAN_STACK_SIZE_KB': '1048576'}
    records = {}
    receipt = {'status': 'RUNNING', 'inputs': inputs, 'targets': pins['targets'],
               'trusted_search_path': trusted_path, 'solution_search_path': solution_path, 'steps': records}
    receipt_path = output / 'receipt.json'
    receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
    try:
        for module in ('Statements', 'Challenge'):
            command = [str(lean), '-t0', '--tstack=400000', '-DautoImplicit=false',
                       '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
                       '-Dpp.unicode.fun=true', '-DmaxHeartbeats=4000000',
                       '--root=' + str(src), '-o', str(trusted / (module + '.olean')), str(src / (module + '.lean'))]
            records['compile-' + module] = execute(command, environment, output, 'compile-' + module, args.timeout)
        # Challenge sorry placeholders are intentional targets; their statements must match the canonical export.
        exported = output / 'challenge.ndjson'
        records['export-challenge'] = execute([str(exporter), 'Challenge', '--', *pins['challenge']['export_roots']],
                                              environment, output, 'export-challenge', args.timeout, exported)
        require(digest(exported) == pins['challenge']['canonical_export_sha256'], 'Canonical challenge export hash mismatch')
        selection = ['--constant=' + name for name in pins['targets']]
        if args.challenge_only:
            receipt['status'] = 'CHALLENGE_PASS'
            receipt['canonical_challenge_export_sha256'] = digest(exported)
            receipt['solution_checked'] = False
            receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
            print('CHALLENGE_PASS: exact canonical export reproduced; no solution checked. Receipt: ' + str(receipt_path))
            return
        command = [str(checker), '--verified', '--jobs=' + str(args.jobs), '--progress=30s', '--olean', '--compare',
                   '--trusted-search-path=' + trusted_path, '--search-path=' + solution_path,
                   *selection, '--', 'Challenge', 'Main']
        records['check-endpoints'] = execute(command, environment, output, 'check-endpoints', args.timeout)
        log = (output / 'check-endpoints.log').read_text()
        require('(--verified)' in log, 'Missing verified-mode acceptance')
        for name in pins['targets']:
            require('theorem ' + name + ' justified by the solution' in log, 'Missing endpoint justification: ' + name)
        require(re.search(r'accepted \d+ declarations, 5 axioms justified by the solution Main \(\d+ declarations accepted\) \(--verified\)', log),
                'Missing complete five-target acceptance')
        require(digest(solution / 'Main.olean') == inputs['solution_main_sha256'], 'Solution Main changed during replay')
        require(digest(checker) == inputs['checker_sha256'] and digest(exporter) == inputs['exporter_sha256'], 'Tool binary changed during replay')
        receipt['status'] = 'PASS'
        receipt['canonical_challenge_export_sha256'] = digest(exported)
        receipt['trusted_object_sha256'] = {name: digest(trusted / (name + '.olean')) for name in ('Statements', 'Challenge')}
        receipt['limitations'] = ['Caller-built binary provenance is identified by hash; source identity alone does not prove how binaries were built.',
            'The checker validates selected formal endpoint dependency closures, not informal geometric adequacy or every declaration in every loaded module.',
            'Dependencies must be immutable during replay. Canonical export pins the trusted challenge dependency closure; full source-to-object provenance belongs to the solution build receipt.']
        temporary = output / 'receipt.json.partial'
        temporary.write_text(json.dumps(receipt, indent=2) + '\n')
        verdict_temporary = output / 'con-leche.verdict.partial'
        verdict_temporary.write_text('exit_code=0\nfive_targets_justified=true\n')
        verdict_temporary.replace(output / 'con-leche.verdict')
        temporary.replace(receipt_path)
        print('PASS: canonical challenge and five verified endpoints. Receipt: ' + str(receipt_path))
    except Exception as error:
        receipt['status'] = 'FAILED'
        receipt['error'] = str(error)
        failed_results = []
        for result_path in sorted(output.glob('*.result.json')):
            result = json.loads(result_path.read_text())
            records[result_path.name.removesuffix('.result.json')] = result
            if result['exit_code'] != 0:
                failed_results.append(result['exit_code'])
        exit_code = failed_results[-1] if failed_results else 1
        verdict_temporary = output / 'con-leche.verdict.partial'
        verdict_temporary.write_text('exit_code=' + str(exit_code) + '\n')
        verdict_temporary.replace(output / 'con-leche.verdict')
        temporary = output / 'receipt.json.partial'
        temporary.write_text(json.dumps(receipt, indent=2) + '\n')
        temporary.replace(receipt_path)
        raise



if __name__ == '__main__':
    main()

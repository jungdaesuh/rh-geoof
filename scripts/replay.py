#!/usr/bin/env python3
"""Assemble pinned sources in a fresh directory, then build and audit Main.

No release or dependency build cache is reused. Caller repositories are read-only
inputs; only committed source snapshots are copied. Preparation is not a proof
check, and the Lean audit is separate from the independent endpoint checker.
"""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import time
import tomllib


BASE_COMMIT = "40e56bab026552e089d7afcfeff08d2defb9c005"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
CHECKS = ("EndpointAudit", "CustomAxiomControl", "SorryControl")
PACK = Path(__file__).resolve().parent.parent


class ReplayError(Exception):
    """An input or a replay check failed; never turn it into a success."""


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def git(repo, *args, check=True):
    env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")
    result = subprocess.run(
        ["git", "-C", str(repo), *args], env=env, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True,
    )
    if check and result.returncode:
        raise ReplayError(f"git {' '.join(args)} failed in {repo}: {result.stderr.strip()}")
    return result


def require_commit(repo, revision):
    if git(repo, "rev-parse", "--verify", revision + "^{commit}").stdout.strip() != revision:
        raise ReplayError(f"Missing exact pinned commit {revision} in {repo}")


def snapshot(repo, tree, destination):
    """Extract tracked sources and internal relative links, excluding build caches."""
    destination.mkdir(parents=True)
    env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")
    command = ["git", "-C", str(repo), "archive", "--format=tar", tree]
    process = subprocess.Popen(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    files = 0
    size = 0
    links = []
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for member in archive:
                rel = PurePosixPath(member.name)
                if rel.is_absolute() or ".." in rel.parts:
                    raise ReplayError(f"Unsafe archive pathname: {member.name}")
                if any(part in {".git", ".lake"} for part in rel.parts):
                    continue
                if re.search(r"\.(?:olean|ilean)(?:\.|$)", member.name):
                    raise ReplayError(f"Compiled Lean object in source snapshot: {member.name}")
                if member.isdir():
                    continue
                if member.issym():
                    target = PurePosixPath(member.linkname)
                    normalized = PurePosixPath(os.path.normpath(str(rel.parent / target)))
                    if target.is_absolute() or ".." in normalized.parts:
                        raise ReplayError(f"Source link escapes its snapshot: {member.name}")
                    links.append((rel, member.linkname))
                    continue
                if not member.isfile():
                    raise ReplayError(f"Source archive contains a special file: {member.name}")
                target = destination.joinpath(*rel.parts)
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as source, target.open("xb") as output:
                    shutil.copyfileobj(source, output)
                target.chmod(0o755 if member.mode & 0o111 else 0o644)
                files += 1
                size += member.size
        stderr = process.stderr.read().decode(errors="replace")
        if process.wait():
            raise ReplayError(f"git archive failed in {repo}: {stderr.strip()}")
        # Install links last, so no archive write can follow one out of its tree.
        for rel, target in links:
            path = destination.joinpath(*rel.parts)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to(target)
        for rel, _ in links:
            resolved = destination.joinpath(*rel.parts).resolve(strict=True)
            if destination.resolve() not in resolved.parents:
                raise ReplayError(f"Source link escapes its snapshot: {rel}")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        process.stdout.close()
        process.stderr.close()
    return {"files": files, "bytes": size, "links": len(links), "tree": tree}


def verify_package():
    receipt = json.loads((PACK / "evidence/receipt.json").read_text())
    if receipt["upstream"]["commit"] != BASE_COMMIT:
        raise ReplayError("Packaged receipt has a different original release pin")
    expected = {item["path"]: item["sha256"] for item in receipt["files"]}
    proof_paths = sorted((PACK / "proofs").glob("*.lean"))
    names = [path.stem for path in proof_paths]
    if not names or any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) for name in names):
        raise ReplayError("Invalid or empty packaged proof module list")
    shipped = {f"proofs/{name}.lean" for name in names}
    recorded = {item["source_path"] for item in receipt["builds"] if item["kind"] == "proof"}
    if shipped != recorded:
        raise ReplayError("Packaged proof set differs from the recorded source set")
    required = sorted(shipped | {f"checks/{name}.lean" for name in CHECKS}
                      | {"patches/geoof-release.patch"})
    for rel in required:
        path = PACK / rel
        if path.is_symlink() or not path.is_file() or sha256(path) != expected.get(rel):
            raise ReplayError(f"Packaged source missing or checksum changed: {rel}")
    return receipt, names, {rel: expected[rel] for rel in required}


def prepare(args, work, record):
    original = args.original.resolve(strict=True)
    require_commit(original, BASE_COMMIT)
    if git(original, "cat-file", "-e", BASE_COMMIT + ":lean/lakefile.toml", check=False).returncode == 0:
        tree = BASE_COMMIT + ":lean"
    elif git(original, "cat-file", "-e", BASE_COMMIT + ":lakefile.toml", check=False).returncode == 0:
        tree = BASE_COMMIT
    else:
        raise ReplayError("Pinned original does not contain the expected Lake project")
    receipt, modules, packaged = verify_package()
    project = work / "project"
    record["original_snapshot"] = snapshot(original, tree, project)
    record["original_commit"] = BASE_COMMIT
    record["packaged_sources"] = packaged
    if (project / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ReplayError("Pinned original lean-toolchain changed")
    lakefile = project / "lakefile.toml"
    config = tomllib.loads(lakefile.read_text())
    if config.get("srcDir") != "src" or config.get("moreLeanArgs") != ["--tstack=400000"]:
        raise ReplayError("Unsupported original Lake source layout or compiler arguments")
    lockfile = project / "lake-manifest.json"
    record["original_lockfile_sha256"] = sha256(lockfile)
    lock = json.loads(lockfile.read_text())
    shutil.copyfile(lockfile, work / "original-lake-manifest.json")
    for item in receipt["patch_sources"]:
        path = project / item["path"]
        if sha256(path) != item["original_sha256"]:
            raise ReplayError(f"Original source mismatch: {item['path']}")
    patch = PACK / "patches/geoof-release.patch"
    for mode in (["--check"], []):
        result = subprocess.run(
            ["git", "apply", *mode, str(patch)], cwd=project,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if result.returncode:
            raise ReplayError(f"Release patch did not apply: {result.stdout.strip()}")
    for item in receipt["patch_sources"]:
        if sha256(project / item["path"]) != item["patched_sha256"]:
            raise ReplayError(f"Patched source mismatch: {item['path']}")
    for name, expected in receipt["original_top_sources_sha256"].items():
        if sha256(project / "src" / (name + ".lean")) != expected:
            raise ReplayError(f"Original top-level theorem source changed: {name}")
    for name in modules:
        target = project / "src" / (name + ".lean")
        if target.exists():
            raise ReplayError(f"Proof module collides with original module: {name}")
        shutil.copyfile(PACK / "proofs" / target.name, target)
        if sha256(target) != packaged["proofs/" + target.name]:
            raise ReplayError(f"Copied proof checksum mismatch: {name}")
    audit = work / "audit"
    audit.mkdir()
    for name in CHECKS:
        shutil.copyfile(PACK / "checks" / (name + ".lean"), audit / (name + ".lean"))
        if sha256(audit / (name + ".lean")) != packaged[f"checks/{name}.lean"]:
            raise ReplayError(f"Copied check checksum mismatch: {name}")
    source = lakefile.read_text().replace(
        'moreLeanArgs = ["--tstack=400000"]',
        'moreLeanArgs = ["--tstack=400000", "--trust=0", "-j1"]', 1,
    )
    source += ("\n# Replay-only library: all shipped, individually checked proof roots.\n"
               "[[lean_lib]]\nname = \"GeoOfProofs\"\nroots = " + json.dumps(modules)
               + '\nleanOptions = {warningAsError = true}\n')
    lakefile.write_text(source)
    tomllib.loads(source)
    record["proof_modules"] = modules
    record["lakefile_sha256"] = sha256(lakefile)
    record["dependencies"] = []
    overrides = []
    if args.dependencies:
        dependencies = args.dependencies.resolve(strict=True)
        for item in lock["packages"]:
            name, rev = item["name"], item["rev"]
            if item["type"] != "git" or item.get("subDir") is not None or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
                raise ReplayError(f"Unsupported pinned dependency entry: {name}")
            repo = dependencies / name
            require_commit(repo, rev)
            relative = ".lake/packages/" + name
            info = snapshot(repo, rev, project / relative)
            info.update({"name": name, "commit": rev})
            record["dependencies"].append(info)
            overrides.append({key: item[key] for key in
                              ("name", "scope", "configFile", "manifestFile", "inherited")})
            overrides[-1].update({"type": "path", "dir": relative})
        write_json(work / "dependency-overrides.json", {"version": lock["version"], "packages": overrides})
        record["dependency_overrides_sha256"] = sha256(work / "dependency-overrides.json")
    record["source_manifest"] = {
        str(path.relative_to(project)): sha256(path)
        for path in sorted((project / "src").rglob("*.lean"))
    }
    record["solution"] = str(project / ".lake/build/lib/lean")
    record["status"] = "prepared-only"
    return project


def build_and_audit(args, work, project, record):
    lean = args.lean.resolve(strict=True)
    lake = lean.parent / "lake"
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("LEAN_", "LAKE_", "ELAN_"))}
    for folder in ("home", "tmp", "logs"):
        (work / folder).mkdir()
    env.update({"PATH": str(lean.parent) + os.pathsep + os.defpath,
                "HOME": str(work / "home"), "TMPDIR": str(work / "tmp"),
                "XDG_CACHE_HOME": str(work / "home/.cache"),
                "LEAN_NUM_THREADS": str(args.jobs), "LEAN_ABORT_ON_PANIC": "1",
                "GIT_TERMINAL_PROMPT": "0"})
    version = subprocess.run([str(lean), "--version"], env=env, capture_output=True, text=True, check=True).stdout.strip()
    if not re.search(r"version 4\.33\.1,.*commit " + LEAN_COMMIT + r", Release\)", version):
        raise ReplayError(f"Expected the pinned Lean 4.33.1 release compiler, got: {version}")
    lake_version = subprocess.run([str(lake), "--version"], env=env, capture_output=True, text=True, check=True).stdout.strip()
    if "Lean version 4.33.1" not in lake_version or LEAN_COMMIT[:7] not in lake_version:
        raise ReplayError(f"Companion Lake has a different toolchain: {lake_version}")
    record["toolchain"] = {"version": version, "lake_version": lake_version,
                           "lean_sha256": sha256(lean), "lake_sha256": sha256(lake)}
    record["commands"] = []
    lake_prefix = [str(lake), "--packages=" + str(work / "dependency-overrides.json"), "--no-cache"]

    def run(label, command, expected_error=None):
        print(f"{label}: running; log {work / 'logs' / (label + '.log')}", flush=True)
        started = time.monotonic()
        log = work / "logs" / (label + ".log")
        with log.open("w") as output:
            result = subprocess.run(command, cwd=project, env=env, stdout=output, stderr=subprocess.STDOUT)
        text = log.read_text(errors="replace")
        record["commands"].append({"label": label, "argv": command, "exit_code": result.returncode,
                                   "seconds": round(time.monotonic() - started, 3), "log_sha256": sha256(log)})
        write_json(work / "replay-receipt.json", record)
        if expected_error is not None:
            if result.returncode <= 0 or re.search(expected_error, text) is None:
                raise ReplayError(f"{label} did not reject its deliberate fault with the expected diagnostic; inspect {log}")
        elif result.returncode:
            raise ReplayError(f"{label} failed with exit code {result.returncode}; inspect {log}")
        elif re.search(r"declaration uses ['‘`]sorry['’`]", text):
            raise ReplayError(f"{label} emitted a sorry diagnostic; inspect {log}")
        print(f"{label}: passed", flush=True)
        return text

    record["status"] = "building"
    run("source-build", [*lake_prefix, "build", "Main", "GeoOfProofs"])
    # Use the build's exact Lake import path, with no inherited LEAN_PATH.
    def check_command(name):
        return [*lake_prefix, "env", str(lean), "--trust=0", "-j1", "--tstack=400000",
                "-DwarningAsError=true", "-DmaxHeartbeats=0", "--root=" + str(work / "audit"),
                "-o", str(work / "audit" / (name + ".olean")), str(work / "audit" / (name + ".lean"))]

    run("CustomAxiomControl", check_command("CustomAxiomControl"),
        r"Forbidden axiom CustomAxiomControl\.unauthorizedAxiom in CustomAxiomControl\.usesUnauthorized")
    run("SorryControl", check_command("SorryControl"), r"declaration uses ['‘`]sorry['’`]")
    text = run("EndpointAudit", check_command("EndpointAudit"))
    if "ENDPOINT_AUDIT PASS" not in text:
        raise ReplayError("EndpointAudit exited successfully without its final success marker")
    main = project / ".lake/build/lib/lean/Main.olean"
    if not main.is_file() or main.is_symlink():
        raise ReplayError("Fresh source build did not produce a regular Main.olean")
    record["main_olean_sha256"] = sha256(main)
    record["status"] = "source-build-and-lean-audit-passed"
    record["scope"] = "Fresh source build and Lean endpoint audit; independent endpoint kernel comparison is a separate command."


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--original", required=True, type=Path, help="Git repository containing exact original release commit (bare is supported)")
    parser.add_argument("--work", required=True, type=Path, help="New, nonexistent output directory outside input repositories")
    parser.add_argument("--dependencies", type=Path, help="Pinned dependency Git repositories at DIR/<manifest package name>; no caches are copied")
    parser.add_argument("--lean", type=Path, help="Pinned Lean 4.33.1 release bin/lean, with companion bin/lake")
    parser.add_argument("--prepare-only", action="store_true", help="Assemble and verify sources only; no Lean or Lake compilation")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="Lean runtime worker threads for Lake (default: 1); compiler invocations use -j1")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not args.prepare_only and (args.lean is None or args.dependencies is None):
        parser.error("full replay requires --lean and --dependencies; use --prepare-only for source assembly")
    work = args.work.absolute()
    if work.exists() or work.is_symlink():
        parser.error("--work must not exist; no existing output is reused or overwritten")
    work = work.resolve()
    for source in [PACK, args.original, args.dependencies, args.lean.parent.parent if args.lean else None]:
        if source is not None and (work == source.resolve() or source.resolve() in work.parents):
            parser.error("--work must be outside the package, original, dependency and toolchain directories")
    work.mkdir(parents=True)
    record = {"schema_version": 1, "status": "preparing", "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
    try:
        project = prepare(args, work, record)
        write_json(work / "replay-receipt.json", record)
        if not args.prepare_only:
            build_and_audit(args, work, project, record)
        write_json(work / "replay-receipt.json", record)
        print(f"{record['status']}: {work}")
        print(f"Solution library (exists after build): {record['solution']}")
        return 0
    except (ReplayError, OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError, tarfile.TarError) as error:
        record.update({"status": "failed", "error": str(error)})
        write_json(work / "replay-receipt.json", record)
        print(f"replay failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())

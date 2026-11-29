#!/usr/bin/env python3
"""Fetch the exact Git source revisions needed by the original Lean project."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


RELEASE = '40e56bab026552e089d7afcfeff08d2defb9c005'


def revision(repo: Path) -> str:
    return subprocess.check_output(
        ['git', '-C', str(repo), 'rev-parse', '--verify', 'HEAD'], text=True
    ).strip()


def fetch_package(output: Path, name: str, url: str, commit: str) -> None:
    target = output / name
    if target.exists():
        if revision(target) != commit:
            raise SystemExit(f'{target} already exists at a different revision')
        print(f'{name} {commit} (already present)', flush=True)
        return
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        repo = Path(tmp) / name
        subprocess.run(['git', 'init', '--quiet', '--bare', str(repo)], check=True)
        cmd = ['git', '-C', str(repo)]
        subprocess.run([*cmd, 'fetch', '--quiet', '--no-tags', '--depth=1', url, commit], check=True)
        subprocess.run([*cmd, 'update-ref', 'HEAD', 'FETCH_HEAD'], check=True)
        if revision(repo) != commit:
            raise SystemExit(f'{name} fetched at the wrong revision')
        repo.rename(target)
    print(f'{name} {commit}', flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--original', required=True, type=Path, help='Git checkout or bare repository containing the pinned original release')
    parser.add_argument('--out', required=True, type=Path, help='directory for the dependency source repositories')
    args = parser.parse_args()
    manifest = json.loads(subprocess.check_output(
        ['git', '-C', str(args.original), 'show', f'{RELEASE}:lake-manifest.json'], text=True
    ))
    args.out.mkdir(parents=True, exist_ok=True)
    for pkg in manifest['packages']:
        fetch_package(args.out, pkg['name'], pkg['url'], pkg['rev'])


if __name__ == '__main__':
    main()

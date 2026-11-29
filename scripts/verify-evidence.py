#!/usr/bin/env python3
"""Validate portable recorded evidence; optional new logs are compared semantically.

This command never invokes Lean or con-leche. --release-src reads the original
release's src directory and applies a copy of the patch in a temporary directory.
"""

import argparse
import collections
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile

RECEIPT_SHA256 = "2c68fd1eab5d7a8cfe498c96ecc20cb47472937f6d80f281b00d8380493e22b4"
COUNTEREXAMPLE_SHA256 = "6e1949240b316286da0b4a61eb68dabe75bdfde89c2427856ef965e008b67357"
BASE_COMMIT = "40e56bab026552e089d7afcfeff08d2defb9c005"
ENDPOINTS = (
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_PATHS = {
    "GlobalTheory.Mem.Top.Bl.geoOf": 9,
    "GlobalTheory.Mem.Top.Bl.canonicalKitClass": 9,
    "ProductionGeoOf.divEx_geoCl_geoOf": 17,
    "FormsPackage.formsAre": 22,
    "LatticeSaturation.saturated": 22,
}
COUNTS = {"proof": 61, "patched_release": 24, "unmodified_release": 9, "total": 94}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_path(root, relative):
    path = PurePosixPath(relative)
    require(not path.is_absolute() and ".." not in path.parts and "\\" not in relative,
            "unsafe manifest path: " + relative)
    result = root.joinpath(*path.parts)
    require(not result.is_symlink() and result.is_file(), "missing regular file: " + relative)
    require(result.resolve().is_relative_to(root.resolve()), "path escapes payload: " + relative)
    return result


def audit_outcomes(text, exact_counts):
    for marker in (
        "ENV_ABSENCE_CHECK PASS", "ENV_PRESENCE_CHECK PASS", "AXIOM_CONTROLS PASS",
        "TERM_CONTROL EndpointAuditControls.goodNegative VISITED 2 HITS []",
        "TERM_CONTROL EndpointAuditControls.badBannedUse VISITED 3 HITS [EndpointAuditControls.fakeBanned]",
        "ENDPOINT_AUDIT PASS",
    ):
        require(text.splitlines().count(marker) == 1, "missing/duplicate audit marker: " + marker)
    rows = re.findall(r"^ENDPOINT_AXIOMS (\S+) \[([^\]]*)\]$", text, re.M)
    printed = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
    for label, entries in (("collected", rows), ("printed", printed)):
        require(len(entries) == 5 and {x[0] for x in entries} == set(ENDPOINTS),
                label + " endpoint set is not exactly the five challenge names")
        for endpoint, axioms in entries:
            require({x.strip() for x in axioms.split(",")} == AXIOMS,
                    "unexpected axioms in " + endpoint)
    reach = re.findall(r"^ENDPOINT_REACH (\S+) VISITED (\d+) FORBIDDEN \[\]$", text, re.M)
    require(len(reach) == 2 and {x[0] for x in reach} == {ENDPOINTS[0], "ALL_5_ENDPOINTS_UNION"},
            "missing empty forbidden-dependency audit")
    counts = {name: int(count) for name, count in reach}
    require(0 < counts[ENDPOINTS[0]] <= counts["ALL_5_ENDPOINTS_UNION"], "invalid closure counts")
    if exact_counts:
        require(counts == {ENDPOINTS[0]: 1487562, "ALL_5_ENDPOINTS_UNION": 1487586},
                "recorded closure counts differ")
    paths = re.findall(r"^RH_TO_GEOOF_PATH (\S+) LEN (\d+) \[([^\]]*)\]", text, re.M)
    require(len(paths) == 5 and {x[0] for x in paths} == set(REQUIRED_PATHS),
            "missing/duplicate positive dependency paths")
    for target, length, sequence in paths:
        names = [x.strip() for x in sequence.split(",")]
        require(len(names) == int(length) and names[0] == ENDPOINTS[0] and names[-1] == target,
                "invalid witness path to " + target)
        require(len(set(names)) == len(names), "cyclic witness path to " + target)
        if exact_counts:
            require(int(length) == REQUIRED_PATHS[target], "recorded path length differs: " + target)
    require(not re.search(r"(?:^|\s)(?:error:|warning:)|sorryAx|Forbidden dependency", text),
            "audit contains failure diagnostics")
    return counts


def checker_outcomes(text, verdict, exact_counts):
    require(verdict.splitlines() == ["exit_code=0", "five_targets_justified=true"],
            "checker verdict is not successful")
    justified = re.findall(r"^con-leche: theorem (\S+) justified by the solution$", text, re.M)
    require(len(justified) == 5 and set(justified) == set(ENDPOINTS),
            "checker did not justify exactly the five challenge names")
    matches = re.findall(
        r"^con-leche: accepted (\d+) declarations, 5 axioms justified by the solution Main "
        r"\((\d+) declarations accepted\) \(--verified\)$", text, re.M)
    require(len(matches) == 1, "missing/duplicate independently verified checker summary")
    challenge, solution = map(int, matches[0])
    require(solution > 0 and challenge > 0, "invalid accepted declaration counts")
    loaded = re.search(r"reading Main.*?loading (\d+) modules", text, re.S)
    require(loaded is not None, "checker Main import count missing")
    for count in (challenge, solution):
        require(re.search(r"^con-leche: check done: " + str(count) + r" declarations\b", text, re.M),
                "checker completion marker missing")
    require(not re.search(r"\b(?:panic|error|failed|rejected)\b", text, re.I), "checker failure diagnostic")
    if exact_counts:
        require((challenge, solution, int(loaded.group(1))) == (51688, 1477666, 186261),
                "recorded checker counts differ")
    return {"challenge": challenge, "solution": solution, "modules": int(loaded.group(1))}


def patch_files(text):
    """Validate filenames of the immutable, hashed unified patch."""
    old = re.findall(r"^--- a/(src/[A-Za-z0-9_/]+\.lean)$", text, re.M)
    new = re.findall(r"^\+\+\+ b/(src/[A-Za-z0-9_/]+\.lean)$", text, re.M)
    require(len(old) == 24 and len(set(old)) == 24 and old == new,
            "patch must modify exactly 24 distinct source files without renaming")
    require(sum(line.startswith("--- ") for line in text.splitlines()) == 24 and
            sum(line.startswith("+++ ") for line in text.splitlines()) == 24,
            "unexpected patch file headers")
    return set(old)


def verify_patched_sources(root, release_src, sources):
    """Copy only allowlisted originals, then use the same git apply as a caller."""
    with tempfile.TemporaryDirectory(prefix="geoof-patch-check-") as directory:
        temporary = Path(directory)
        for item in sources:
            original = safe_path(release_src, item["path"].removeprefix("src/")).read_bytes()
            require(digest(original) == item["original_sha256"],
                    "original source differs: " + item["path"])
            target = temporary / item["path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(original)
        result = subprocess.run(
            ["git", "apply", "--", str(root / "patches/geoof-release.patch")],
            cwd=temporary, capture_output=True, text=True, check=False,
        )
        require(result.returncode == 0, "git apply failed on copied original sources")
        for item in sources:
            patched = safe_path(temporary, item["path"])
            require(digest(patched.read_bytes()) == item["patched_sha256"],
                    "reconstructed patched source differs: " + item["path"])


def verify(root, release_src=None):
    receipt_path = safe_path(root, "evidence/receipt.json")
    require(digest(receipt_path.read_bytes()) == RECEIPT_SHA256, "portable receipt digest differs")
    receipt = json.loads(receipt_path.read_text())
    require(receipt["schema_version"] == 1 and receipt["evidence_kind"] == "recorded-verification",
            "wrong evidence schema/kind")
    require(receipt["upstream"]["commit"] == BASE_COMMIT, "wrong upstream commit")
    require(receipt["endpoints"] == list(ENDPOINTS) and set(receipt["allowed_axioms"]) == AXIOMS,
            "wrong endpoint or axiom contract")
    files = receipt["files"]
    names = [x["path"] for x in files]
    require(len(names) == 70 and len(set(names)) == 70, "wrong shipped file count")
    for item in files:
        data = safe_path(root, item["path"]).read_bytes()
        require(len(data) == item["bytes"] and digest(data) == item["sha256"],
                "shipped byte digest differs: " + item["path"])
    # This later check has its own digest. The original build receipt stays pinned.
    counterexample = "checks/OriginalWitnessCounterexample.lean"
    require(digest(safe_path(root, counterexample).read_bytes()) == COUNTEREXAMPLE_SHA256,
            "original witness counterexample source differs")
    payload_names = {*names, counterexample}
    for directory in ("proofs", "checks", "patches", "evidence/logs"):
        candidates = (root / directory).glob("*.lean") if directory == "checks" else (root / directory).rglob("*")
        actual = {p.relative_to(root).as_posix() for p in candidates if p.is_file()}
        expected = {x for x in payload_names if x.startswith(directory + "/")}
        require(actual == expected, "unexpected or missing payload files under " + directory)
    builds = receipt["builds"]
    require(len({x["module"] for x in builds}) == 94, "duplicate/missing build modules")
    counts = dict(collections.Counter(x["kind"] for x in builds))
    counts["total"] = sum(counts.values())
    require(counts == COUNTS == receipt["build_counts"], "build counts differ")
    for item in builds:
        require(item["exit_code"] == 0 and item["trust_level"] == 0, "build did not pass at trust zero")
        for key in ("source_sha256", "recorded_olean_sha256", "recorded_build_log_sha256"):
            require(re.fullmatch(r"[0-9a-f]{64}", item[key]), "invalid recorded build digest")
        if item["kind"] == "proof":
            require(item["warnings_as_errors"], "proof warnings were not errors")
            require(digest(safe_path(root, item["source_path"]).read_bytes()) == item["source_sha256"],
                    "proof source differs from checked build: " + item["module"])
    patch = patch_files(safe_path(root, "patches/geoof-release.patch").read_text())
    patch_sources = receipt["patch_sources"]
    require(len(patch_sources) == 24 and set(patch) == {x["path"] for x in patch_sources},
            "patch does not cover exactly the recorded 24 files")
    patched_builds = {x["source_path"]: x for x in builds if x["kind"] == "patched_release"}
    for item in patch_sources:
        require(patched_builds[item["path"]]["source_sha256"] == item["patched_sha256"],
                "patched source digest does not match build receipt")
    if release_src is not None:
        verify_patched_sources(root, release_src, patch_sources)
        for item in builds:
            if item["kind"] == "unmodified_release":
                source = safe_path(release_src, item["source_path"].removeprefix("src/"))
                require(digest(source.read_bytes()) == item["source_sha256"], "unmodified source differs")
        for name, expected in receipt["original_top_sources_sha256"].items():
            require(digest(safe_path(release_src, name + ".lean").read_bytes()) == expected,
                    "original top-level source differs: " + name)
    log = lambda name: safe_path(root, "evidence/logs/" + name).read_text()
    audit = audit_outcomes(log("EndpointAudit.log"), exact_counts=True)
    checker = checker_outcomes(log("con-leche.log"), log("con-leche.verdict"), exact_counts=True)
    controls = {x["module"]: x for x in receipt["controls"]}
    require(set(controls) == {"EndpointAudit", "CustomAxiomControl", "SorryControl"}, "wrong controls")
    for item in controls.values():
        require(digest(safe_path(root, item["source_path"]).read_bytes()) == item["source_sha256"],
                "control source differs from recorded build")
    require(controls["EndpointAudit"]["exit_code"] == 0, "recorded audit failed")
    require(controls["CustomAxiomControl"]["exit_code"] != 0 and
            log("CustomAxiomControl.log") == "checks/CustomAxiomControl.lean:9:0: error: Forbidden axiom "
            "CustomAxiomControl.unauthorizedAxiom in CustomAxiomControl.usesUnauthorized\n",
            "custom axiom rejection evidence differs")
    require(controls["SorryControl"]["exit_code"] != 0 and
            log("SorryControl.log") == "checks/SorryControl.lean:3:8: warning: declaration uses `sorry`\n",
            "sorry rejection evidence differs")
    return audit, checker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--release-src", type=Path, help="read-only original pinned release src directory")
    parser.add_argument("--checker-log", type=Path, help="optional caller-produced con-leche log")
    parser.add_argument("--checker-verdict", type=Path, help="verdict accompanying --checker-log")
    parser.add_argument("--endpoint-log", type=Path, help="optional caller-produced EndpointAudit log")
    args = parser.parse_args()
    require(bool(args.checker_log) == bool(args.checker_verdict), "supply both checker log and verdict")
    verify(args.root.resolve(), args.release_src.resolve() if args.release_src else None)
    print("PASS: 70 shipped files match recorded inputs; 94 build digest records are consistent.")
    print("PASS: the separately checked original witness counterexample matches its source digest.")
    print("PASS: recorded five-endpoint checker verdict, axiom audit, dependency paths, and rejection controls.")
    if args.release_src:
        print("PASS: 24 patched source digests reconstructed from originals; 9 unmodified rebuild sources match.")
    if args.checker_log:
        checker_outcomes(args.checker_log.read_text(), args.checker_verdict.read_text(), exact_counts=False)
        print("PASS: caller-produced checker log reports the same five independently justified endpoints.")
    if args.endpoint_log:
        audit_outcomes(args.endpoint_log.read_text(), exact_counts=False)
        print("PASS: caller-produced endpoint audit reports matching semantic outcomes.")
    print("Recorded evidence verified. Lean and con-leche were not run by this command.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, json.JSONDecodeError) as error:
        print("FAIL: " + str(error), file=sys.stderr)
        sys.exit(1)

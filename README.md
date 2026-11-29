# A geometric witness for the original Lean proof of the Riemann Hypothesis

Alpöge’s original release defined `anyGeometry` to return `True` for every input. The same source defined a stronger condition, `geoOf`, that calls for a geometric family matching the arithmetic data. This patch supplies that family for the rows used by the proof. It replaces the placeholder in the 24 original files that named it. The statements of the five challenge theorems and the original `Main.lean` are unchanged. [Original release](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005) · [Alpöge’s announcement](https://alpo.ge/remark.pdf)

## What the proof establishes

- The local charts reproduce the prescribed integral lattices and bilinear pairings. [Lattice saturation](proofs/LatticeSaturation.lean)
- The geometric family meets the release’s modular-forms specification. This includes matching test points, values of the forms at those points under the specified valuations, and the integral lattice of forms. [Forms package](proofs/FormsPackage.lean)
- The production rows admit a divisor satisfying `geoOf canonicalKitClass`. The patch applies this result where the original proof selected a divisor. [Divisor construction](proofs/ProductionGeoOf.lean) · [Release patch](patches/geoof-release.patch)

The original choice of divisor fails `geoOf` for every row. Its model treats every divisor as having nonnegative degree on every curve, but the negative hyperplane on the projective line has degree −1. Installing the prescribed surface data leaves this obstruction in place. [Original witness counterexample](checks/OriginalWitnessCounterexample.lean)

## Recorded verification

Lean 4.33.1 compiled 94 modules at trust level zero. These comprised the 24 changed release modules, 61 proof modules and nine unchanged modules rebuilt against the patch, including `Main`. The run reused pinned compiled dependencies for the rest of the release.

The endpoint audit traced the proof of `riemannHypothesis` through the new divisor construction, forms comparison and lattice theorem. It found no reference to `anyGeometry` or `New.grh` among the dependencies of the five challenge theorems. All five depend only on `propext`, `Classical.choice` and `Quot.sound`. [Lean audit source](checks/EndpointAudit.lean) · [Audit output](evidence/logs/EndpointAudit.log)

The external checker `con-leche` accepted 1,477,666 solution declarations and matched all five theorem statements against the pinned challenge. These are Mathlib’s Riemann Hypothesis, the explicit statement about zeta zeros, and three statements about Dirichlet L-functions. [Five checker verdicts](evidence/logs/con-leche.log#L103-L108) · [Build receipt](evidence/receipt.json) · [Checker implementation](https://github.com/leanprover/con-leche/tree/5dc36dc15b7bee891a02406b78a8ac816a47baad)

## Check the evidence

From the repository root, run the following with Python 3.11 or later. It verifies the distributed source files and logs against their recorded digests, and checks each theorem name, axiom list and expected audit result. It takes seconds and requires no Lean installation. [Evidence and controls](evidence/README.md)

```sh
python3 scripts/verify-evidence.py
```

## Rebuild from source

Use Git and the Lean toolchain manager `elan` on Linux. Choose a work directory with room for the original project, its dependencies and their compiled files. The source build is substantially larger than the standalone patch. Run these commands from this repository.

```sh
work="$HOME/rh-geoof-work"
mkdir -p "$work"
git clone --no-checkout --single-branch --depth 1 --branch original \
  https://github.com/leanprover-community/riemann-hypothesis.git "$work/upstream"
python3 scripts/fetch-dependencies.py --original "$work/upstream" --out "$work/dependencies"
elan toolchain install leanprover/lean4:v4.33.1
lean_root="$(lean +leanprover/lean4:v4.33.1 --print-prefix)"
```

For a quick source check, assemble a separate copy. This checks the original and patched file hashes, installs all 61 proof files and records the exact dependency revisions.

```sh
python3 scripts/replay.py --original "$work/upstream" --dependencies "$work/dependencies" \
  --work "$work/prepared" --prepare-only
```

For a full source build and Lean audit, choose a new output directory. The script builds `Main` and all 61 proof files, runs the two rejection controls and audits the five endpoints. The release project and audit use `--trust=0`. External packages use their own compiler settings.

```sh
python3 scripts/replay.py --original "$work/upstream" --dependencies "$work/dependencies" \
  --work "$work/replay" --lean "$lean_root/bin/lean"
```

After the build, check the counterexample separately and print the axioms used by its four conclusions.

```sh
witness="$PWD/checks/OriginalWitnessCounterexample.lean"
(cd "$work/replay/project" && "$lean_root/bin/lake" --packages="$work/replay/dependency-overrides.json" \
  --no-cache env "$lean_root/bin/lean" --trust=0 -DwarningAsError=true "$witness")
```

For the independent comparison against the original challenge, follow the checker guide after the build completes. The distributed verdict comes from the recorded 94-module rebuild. During packaging we assembled the pinned sources, reproduced the trusted challenge export and ran a negative control. The checker rejected a solution that used the right theorem names but gave them the statement `True`. A full build from clean dependency sources and a repeat of the five-theorem check on that build remain untested. [Source build details](scripts/replay-build.md) · [Independent checker instructions](checks/challenge/README.md)

## Relation to earlier work

The original release already passed independent verification. The community subsequently removed the unused geometry requirement in pull request 466. This construction retains the stronger requirement and discharges it within the original release. [Original verification](https://math.mit.edu/~drew/grh/) · [Community pull request 466](https://github.com/leanprover-community/riemann-hypothesis/pull/466)

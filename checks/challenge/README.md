# Standalone endpoint check

The recorded check compares the compiled solution with a separately compiled
canonical challenge using `con-leche --verified --olean --compare`. The checker
is written in Lean with a native helper for hashing large integers. It uses
Lean 4.36.0. The proof, trusted challenge and exporter use Lean 4.33.1.
[Checker source](https://github.com/leanprover/con-leche/tree/5dc36dc15b7bee891a02406b78a8ac816a47baad)

`pins.json` records exact public revisions and historical binary hashes. Both tool
checkouts must match the pinned Git commits with no tracked changes or extra build
source files. There is no working-tree patch. `dependencies.json` is the original release's package lock.
The supplied challenge source matches the
[canonical public challenge](https://github.com/leanprover-community/riemann-hypothesis/blob/f1f6d65420dbbf36d6cfdac1af8d79511a855a5b/src/Challenge.lean).
Its five `sorry` placeholders are intentional comparison targets; the solution
must justify the exact statements. The canonical export hash is
`bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9`.

Run these commands from this repository, after `scripts/replay.py` has built the
patched project at `$HOME/rh-geoof-work/replay/project` (or set `replay_work` to the work
directory you used). Linux Bubblewrap, Git, Python 3.11+ and elan are required.

```sh
replay_work="$HOME/rh-geoof-work/replay"
tools="$HOME/rh-geoof-work/tools"
mkdir -p "$tools"
git clone https://github.com/leanprover/con-leche.git "$tools/con-leche"
git -C "$tools/con-leche" checkout --detach 5dc36dc15b7bee891a02406b78a8ac816a47baad
(cd "$tools/con-leche" && lake build con-leche)
git clone https://github.com/leanprover/lean4export.git "$tools/lean4export"
git -C "$tools/lean4export" checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
(cd "$tools/lean4export" && lake +leanprover/lean4:v4.33.1 build lean4export)
lean_root="$(lean +leanprover/lean4:v4.33.1 --print-prefix)"
python3 scripts/check-endpoints.py \
  --checker-source "$tools/con-leche" \
  --exporter-source "$tools/lean4export" \
  --lean "$lean_root/bin/lean" \
  --project "$replay_work/project" \
  --output "$replay_work/endpoint-check" --jobs 2
```

The exporter repository pins 4.33.0; the explicit build override uses 4.33.1
without editing its source. `--project` checks the project's dependency lock and
uses its solution library plus every built locked package library. Source snapshots
without `.git` metadata are supported; the replay build receipt supplies their
source provenance. Unbuilt locked packages are recorded, and a missing required
module makes the challenge or checker fail. No package paths need manual listing.

The output directory must be new and outside the input trees and this repository.
Use `--validate-only` to inspect source/runtime/path validation without compiling.
Use `--challenge-only --output "$replay_work/challenge-check"` to compile and export
the trusted challenge and reproduce the canonical hash without checking a solution.
For externally assembled builds, `--solution` and repeated `--dependencies` library
roots remain supported in place of `--project`.

The full command compiles the isolated trusted challenge at trust level zero,
checks its canonical export hash, and invokes the verified checker. The challenge
loads modules only from the trusted path, which contains the challenge, the pinned
dependencies and Lean's core library. The solution looks there first and uses its
own compiled directory as the fallback. The checker requires explicit justification
of all five endpoints before writing a `PASS` receipt. A challenge-only receipt says
`CHALLENGE_PASS` and `solution_checked: false`. Logs and exact commands remain in
the output directory. The checker log is `check-endpoints.log`; successful checks
write `con-leche.verdict` with `exit_code=0` and `five_targets_justified=true`, usable
by `scripts/verify-evidence.py`. Caught errors write a `FAILED` receipt and nonzero
verdict. Abrupt process termination can leave `RUNNING`; neither is `PASS`.

The recorded endpoint check took about 42 minutes using 14 workers and peaked near
27 GiB; two workers may need longer than the default three-hour subprocess timeout
(`--timeout` changes it). Caller-built executable hashes are recorded and compared
with historical hashes; source identity alone does not certify their build.
Dependencies must stay immutable during replay. The checker validates selected
formal endpoint dependency closures, not all declarations in loaded modules or
informal geometric correctness.

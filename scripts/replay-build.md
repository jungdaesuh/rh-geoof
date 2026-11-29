# Source replay

`replay.py` needs Python 3.11 or newer, Git, and a caller-supplied Lean **4.33.1
release** toolchain (compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Full builds also need the native
build tools required by the original Lake packages. All paths below are chosen
by the caller; this repository supplies no compiled Lean objects.

The original input must be a separate Git repository containing
`40e56bab026552e089d7afcfeff08d2defb9c005`. A bare or shallow repository is fine
if it contains that exact commit. The script archives that commit, so local
uncommitted changes and the input repository's current branch are not used.

Fetch the nine dependency source repositories with the adjacent helper, or
provide them yourself at `DEPS/<name>` with the exact commit objects named by
the release's root `lake-manifest.json`. The helper's `--help` describes its
arguments. Source preparation can run without dependencies:

```sh
python3 scripts/replay.py --original /path/original-release \
  --work /path/new-source-preview --prepare-only
```

Include dependencies to preview the entire source workspace:

```sh
python3 scripts/replay.py --original /path/original-release \
  --dependencies /path/pinned-dependencies \
  --work /path/new-full-preview --prepare-only
```

Every `--work` must be nonexistent and outside all input directories. A preview
is an assembly check, not a compilation result; the script deliberately does
not resume it. To build and audit, choose another fresh output directory:

```sh
python3 scripts/replay.py --original /path/original-release \
  --dependencies /path/pinned-dependencies \
  --lean /path/lean-4.33.1/bin/lean \
  --work /path/new-full-replay -j 1
```

The command writes the patched release under `WORK/project`, logs under
`WORK/logs`, and a machine-readable `WORK/replay-receipt.json`. A failed run
retains its partial sources and diagnostics and exits nonzero. Neither the
original repository nor dependency repositories are modified.

The historical Lake file uses `src` and does not register the new top-level
proof modules. The replay copy adds a `GeoOfProofs` library containing every
packaged proof root and runs the equivalent of:

```sh
lake --packages=/path/WORK/dependency-overrides.json --no-cache \
  build Main GeoOfProofs
```

The release compiler invocations use `--trust=0` and one compiler thread; the
new proof library also treats warnings as errors. `-j` sets Lake's Lean runtime
worker threads. Original package-specific Lean options are retained. The script
then runs `checks/EndpointAudit.lean` with `--trust=0` and warnings as errors,
and checks that `CustomAxiomControl` and `SorryControl` each fail with their
specific expected diagnostic. A generic compiler or import failure cannot pass
either negative control. Successful endpoint auditing checks the five theorem
axiom sets, absence of the removed declarations, forbidden dependency closure,
and required paths through the genuine geometry proofs.

The original lockfile is retained unchanged. The generated override file points
Lake at source snapshots whose commits were checked against that lockfile;
Git metadata, local edits and `.lake` caches are not copied. Inherited Lean/Lake
import-path variables are cleared. No release or dependency compiled cache is
reused, and Lake cache downloads are disabled. This is a **full source build**,
which can be much more expensive than the recorded targeted rebuild. Allow
substantial time and free disk space; preparation reports source byte counts in
its receipt but does not predict build-output size.

Once all Git sources and the toolchain are available, source assembly requires
no network. The path overrides avoid dependency Git fetches. A full build can
still fail offline if a pinned package's native/widget build requires external
tools or assets; the script does not provide an operating-system network
sandbox or fetch such assets. It fails rather than substituting cached proof
objects or changing dependency versions.

The Lean audit is distinct from the independent endpoint kernel comparison.
After a successful full build, run the adjacent checker with the fresh project:

```sh
python3 scripts/check-endpoints.py --project /path/new-full-replay/project \
  --checker-source /path/con-leche --exporter-source /path/lean4export \
  --lean /path/lean-4.33.1/bin/lean --output /path/new-endpoint-check
```

That command has its own pinned checker/exporter requirements; see its `--help`
and `checks/challenge/README.md`. Recorded evidence in `evidence/` describes a
completed historical targeted rebuild and audit. Neither source preparation nor
validation of those recorded checksums claims that a fresh full build ran.

# Recorded verification evidence

Run from the repository root:

```sh
python3 scripts/verify-evidence.py
```

This checks the bytes of 61 proof sources, the 24-file release patch, three audit/control sources, and five selected logs/verdict files against `receipt.json`. It also checks the recorded checker verdict for exactly five challenge endpoints, their axiom lists, empty forbidden-dependency results, five positive dependency paths, and the two rejection controls. The receipt records source, compiled-object, and original build-log digests for all 94 compiled modules. The verifier pins the receipt's SHA-256 digest.

This command validates recorded evidence. It does not run Lean or the independent `con-leche` kernel checker. Hashes link these sources and outputs to the recorded build; they are not a signature or independent authentication of the publisher. The evidence establishes the reported formal checks, not agreement of all unchanged source declarations with informal mathematics.

The original release is pinned to commit `40e56bab026552e089d7afcfeff08d2defb9c005` of [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005). Compilation used Lean 4.33.1 at trust level zero. All 61 proof modules additionally treated warnings as errors. The independent checker ran in `--olean --compare --verified` mode with separate trusted challenge and solution search paths; its completed log reports 1,477,666 accepted solution declarations and 51,688 accepted challenge declarations.

`EndpointAudit.lean` traversed 1,487,562 declarations from `riemannHypothesis` and 1,487,586 declarations in the union of all five endpoint closures. Each endpoint's only collected axioms were `propext`, `Classical.choice`, and `Quot.sound`. Exact endpoint and forbidden/required declaration names are recorded in the receipt and audit source.

For an original checkout whose `src` directory is `$RELEASE_SRC`, additionally copy the 24 allowlisted original files to a temporary directory, run `git apply` there, and check the original and patched digests:

```sh
python3 scripts/verify-evidence.py --release-src "$RELEASE_SRC"
```

This reads the checkout without modifying it. Git is required; no build is needed. The temporary copies are removed on exit. It also checks the nine unchanged sources rebuilt in the recorded run, including `Main.lean`, and the unchanged `Statements.lean` source.

After performing your own verification, compare its semantic outputs:

```sh
python3 scripts/verify-evidence.py \
  --checker-log "$CHECKER_LOG" --checker-verdict "$CHECKER_VERDICT" \
  --endpoint-log "$ENDPOINT_LOG"
```

The checker verdict file must contain exactly:

```text
exit_code=0
five_targets_justified=true
```

Caller-produced logs are additional inputs, not newly executed checks. They must report the same five independently justified endpoints, standard axiom lists, empty forbidden-dependency results, and valid positive dependency paths. Their timings, object bytes, traversal counts, and path lengths need not equal the historical run. Successful source builds on other paths or platforms are not required to reproduce the recorded `.olean` hashes.

Only explicitly selected diagnostic logs are distributed. The independent checker log, verdict, and endpoint audit log are byte-identical to their recorded originals. In the two control diagnostics, only the source pathname was replaced with `checks/CustomAxiomControl.lean` or `checks/SorryControl.lean`; original diagnostic hashes and the transformation are recorded separately. Original build logs and compiled objects are not distributed, so their recorded digests are identifiers, not files verified by the portable command.

`CustomAxiomControl` failed in the compiler because its explicit axiom audit detected an unauthorized axiom. `SorryControl` produced a compiler warning with compiler exit status zero; the build harness rejected that warning, recorded exit status one, and withheld object promotion. The receipt distinguishes these statuses.

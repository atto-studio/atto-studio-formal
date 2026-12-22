# Additive notes — atto-studio-formal

Date: 2026-12-20. Branch: `additive-tests-docs-2026-12-20`.

## What was added

- `tests/additive_contracts.rs` — new integration tests using only the public
  API, covering cases not exercised by `tests/formal.rs`:
  - Bound 1 (smallest legal bound) for all three models, fixed and buggy;
    `MAX_BOUND` for the revision model and larger-than-default bounds for
    permission/cancellation; `usize::MAX` rejected.
  - `ModelId` parsing is case-sensitive; slug/`Display` round-trips; dispatch
    agrees with the direct check functions.
  - Obligation and `TraceLink` length boundaries (id 64/65, property 512/513,
    assumption/gap 256/257, traceability count at `MAX_TRACEABILITY`, link
    field 160/161, backslash and control characters).
  - `FormalReport` tampering: schema/checker/revision validation, empty or
    duplicated results/controls, unknown control references, empty
    counterexample traces, `EXTERNAL:` prefix acceptance, `to_json`
    validation, unknown JSON fields, and the 4 MiB `from_json` limit.
  - Model-specific SMT-LIB/TLA+ artifact contents and rejection of invalid
    obligations; stable `FormalError` codes and displays.
  - CLI rejection of missing flag values and malformed revisions.
- This document.

No existing file was modified and no dependency was added.

## Atto fixture

Skipped: this crate has no `fixtures/` directory and no `.atto` inputs in its
public API (it checks abstract models, not Atto source). The integration
crate, which owns the `.atto` fixtures, gained the new fixture instead.

## Remaining gaps

- Windows builds/tests are **NOT_EXECUTED** (no Windows runner configured);
  only macOS/Linux evidence exists. External SMT/TLA+ execution is also
  **NOT_EXECUTED** — artifacts are generated, never solved.
- Licensing is pending: there is no `LICENSE` file and public visibility is
  not a license grant.
- `publish = false` in `Cargo.toml`: the crate is not published to crates.io.
- Bounded checking only: `UNSAT` within a bound is not a proof of
  implementation correctness, and traceability links are reviewed metadata,
  not mechanized refinement.

## Future work

1. Run the generated SMT-LIB/TLA+ artifacts through a real solver/TLC in CI
   and record the outcome as `EXTERNAL:` evidence instead of `NOT_EXECUTED`.
2. Add a Windows CI runner and qualify the bounded checker there before
   claiming Windows support.
3. Mechanize at least one refinement link (e.g. revision protocol to the
   collab session apply path) so traceability is checked, not just reviewed.

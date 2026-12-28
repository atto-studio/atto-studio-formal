# atto-studio-formal

Formal assurance for [Atto Studio](https://github.com/atto-studio), a native Rust desktop IDE and model-independent agent harness.

## Status

> Status: local hardened bounded explicit-state checker for small abstract models, with negative controls and deterministic external-tool artifact generation. Nothing is published; Linux CI passed on GitHub Actions; Windows and other non-host platforms are NOT_EXECUTED.

## Implementation status

- Bounded explicit-state models for revision monotonicity, permission enforcement (including delegation) and cancellation/recovery with epoch fencing.
- Negative buggy control models must produce counterexample traces; absence of bounded violations is reported only as bounded UNSAT.
- Obligations, traceability metadata and explicit refinement gaps in `FormalReport` JSON/Markdown.
- Deterministic SMT-LIB and TLA+ artifact generation.
- CLI: `atto-formal version|run|artifacts`.

## Build and test

Use a current stable Rust toolchain (verified with rustc/cargo 1.98.0):

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --all-features -- -D warnings
cargo test --all-targets --all-features
```

## Verification record

- Date: 2026-12-20
- Platform: macOS 26.6.2 arm64 (Apple Silicon)
- Toolchain: rustc 1.98.0 (88d9e12ae 2026-08-18), cargo 1.98.0 (797e8a9bc 2026-08-05)
- Implementation revision: `9a5493e06df826530c1e1218cc1cbc866c0b6ffc` (this README status update is the following documentation-only commit)
- Source audit: no `LICENSE` file added (licensing pending); `#![forbid(unsafe_code)]`; crate lints deny `clippy::all` and `missing_docs`; shell-interpolation greps clean; `src` has no `unwrap`/`expect` (test code uses `expect` only in tests).
- Evidence labels: `VERIFIED` = command executed locally with the stated outcome; `FAILED` = executed and failed (none at final verification); `NOT_EXECUTED` = not run or not available.

| Check | Outcome |
| --- | --- |
| Formatting: `cargo fmt --all -- --check` | VERIFIED (pass) |
| Lints: `cargo clippy --all-targets --all-features -- -D warnings` | VERIFIED (pass) |
| Tests: `cargo test --all-targets --all-features` | VERIFIED (7 passed, 0 failed) |
| External SMT solver execution on generated SMT-LIB artifacts | NOT_EXECUTED: no solver is invoked |
| TLC model checking on generated TLA+ artifacts | NOT_EXECUTED: no TLC is invoked |
| GitHub Actions CI on `ubuntu-latest` | VERIFIED (run 50699889230 passed for revision `7c07e503b54304f83ddce29679b97926a5d6c88c`) |
| Windows builds/tests | NOT_EXECUTED (no Windows runner configured) |

## Known limitations and non-claims

- The in-crate checker is not an SMT solver or TLC; bounded UNSAT is not a proof of implementation correctness.
- Traceability entries are reviewed metadata links, not mechanically verified refinement proofs; refinement gaps are listed in reports.
- Linux CI passed on GitHub Actions; Windows execution is NOT_EXECUTED.


## Scope

- Document revision invariants
- permission enforcement
- cancellation and recovery
- SMT and model checking

## Security and correctness requirements

State assumptions, model bounds and refinement gaps; distinguish proofs of models from implementation correctness; include negative controls.

## Qualification criteria

Record solver versions, obligations, SAT/UNSAT outcomes and counterexamples; require implementation traceability. Record exact revisions, commands and actual outcomes. Unexecuted checks remain NOT_EXECUTED.

## First implementation milestone

Execute bounded proof obligations and negative counterexample controls.

## Ecosystem

- [Desktop IDE](https://github.com/atto-studio/atto-studio.rs): source files, agent chats and terminal tabs in one Rust workspace.
- [Harness](https://github.com/atto-studio/atto-harness.rs): model-independent execution.
- [Internal protocol](https://github.com/atto-studio/atto-studio-protocol.rs): versioned contracts.
- [Atto language and tooling](https://github.com/atto-lang): canonical language and developer services.

## Engineering principles

Local-first, explicit permissions, bounded resources, reproducible evidence and clear ownership boundaries. Do not duplicate desktop components or upstream compiler tooling.

## Roadmap

1. Establish documentation.
2. Define architecture, schemas and fixtures.
3. Implement and qualify the first milestone with positive and negative tests.

## Contributing

Use focused pull requests, document limitations and distinguish executed tests from planned work. Licensing remains pending; public visibility is not a license grant. Report suspected vulnerabilities privately to maintainers; a dedicated disclosure channel is pending. Never commit credentials or private source.

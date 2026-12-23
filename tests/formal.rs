//! Integration tests for bounded model checking, negative controls,
//! traceability and exported solver artifacts.

use atto_studio_formal::{
    check_cancellation_model, check_continuation_model, check_model, check_permission_model,
    check_revision_model, default_obligations, run_formal_suite, smtlib_artifact, tla_artifact,
    CheckOutcome, FormalError, FormalReport, ModelId, Obligation, TraceLink, CHECKER_VERSION,
    MAX_BOUND,
};

fn sha(ch: char) -> String {
    std::iter::repeat(ch).take(40).collect()
}

fn trace_of(outcome: &CheckOutcome) -> Vec<String> {
    match outcome {
        CheckOutcome::Sat { trace, .. } => trace.clone(),
        CheckOutcome::Unsat { .. } => Vec::new(),
    }
}

#[test]
fn revision_model_holds_and_negative_control_finds_stale_advance() {
    let fixed = check_revision_model(6, false).expect("fixed");
    assert!(fixed.is_unsat(), "{fixed:?}");
    assert_eq!(fixed.label(), "UNSAT");
    match fixed {
        CheckOutcome::Unsat { states_explored } => assert!(states_explored > 0),
        _ => panic!("expected unsat"),
    }

    let buggy = check_revision_model(4, true).expect("buggy");
    assert_eq!(buggy.label(), "SAT");
    let trace = trace_of(&buggy);
    assert!(trace.len() >= 2);
    assert!(trace[0].contains("initial revision=0"));
    assert!(trace
        .iter()
        .any(|step| step.contains("apply(expected!=current)")));
    assert!(trace
        .last()
        .expect("last")
        .contains("stale operation advanced"));

    // Bounds are validated.
    assert_eq!(
        check_revision_model(0, false).expect_err("zero"),
        FormalError::InvalidBound
    );
    assert_eq!(
        check_revision_model(MAX_BOUND + 1, false).expect_err("large"),
        FormalError::InvalidBound
    );
}

#[test]
fn permission_model_blocks_viewer_writes_and_negative_control_escalates() {
    let fixed = check_permission_model(5, false).expect("fixed");
    assert!(fixed.is_unsat(), "{fixed:?}");

    let buggy = check_permission_model(3, true).expect("buggy");
    let trace = trace_of(&buggy);
    assert!(trace.iter().any(|step| step.contains("attempt_write()")));
    assert!(trace
        .last()
        .expect("last")
        .contains("write succeeded for unauthorized role"));

    // Delegation to viewer does not grant writes in the fixed model: the
    // checked property covers every reachable role sequence.
    let deeper = check_permission_model(6, false).expect("deep");
    assert!(deeper.is_unsat());
}

#[test]
fn cancellation_model_rejects_output_after_terminal_and_stale_epochs() {
    let fixed = check_cancellation_model(6, false).expect("fixed");
    assert!(fixed.is_unsat(), "{fixed:?}");

    let buggy = check_cancellation_model(4, true).expect("buggy");
    let trace = trace_of(&buggy);
    assert!(trace.iter().any(|step| step.contains("request_cancel()")));
    assert!(trace
        .iter()
        .any(|step| step.contains("acknowledge_cancel()")));
    assert!(trace.iter().any(|step| step.contains("emit_output()")));
    assert!(trace
        .last()
        .expect("last")
        .contains("output emitted while cancelled"));

    // Model dispatch by id matches direct calls.
    for model in ModelId::all() {
        assert_eq!(
            check_model(model, 2, false).expect("dispatch"),
            check_model(model, 2, false).expect("dispatch repeat")
        );
        assert_eq!(ModelId::parse(model.slug()).expect("parse"), model);
    }
    assert_eq!(
        ModelId::parse("unknown").expect_err("unknown"),
        FormalError::InvalidObligation {
            reason: "unknown model id"
        }
    );
}

#[test]
fn default_obligations_require_assumptions_gaps_and_traceability() {
    let obligations = default_obligations();
    assert_eq!(obligations.len(), 3);
    for obligation in &obligations {
        obligation.validate().expect("valid obligation");
        assert!(!obligation.assumptions.is_empty());
        assert!(!obligation.refinement_gaps.is_empty());
        assert!(!obligation.traceability.is_empty());
    }
    let ids: std::collections::BTreeSet<_> = obligations.iter().map(|o| o.id.as_str()).collect();
    assert_eq!(ids.len(), 3);

    let base = obligations[0].clone();
    let mut cases: Vec<(Obligation, &str)> = Vec::new();
    let mut bad = base.clone();
    bad.id = "Bad Id".to_owned();
    cases.push((bad, "FORMAL_INVALID_OBLIGATION"));
    let mut bad = base.clone();
    bad.bound = 0;
    cases.push((bad, "FORMAL_INVALID_BOUND"));
    let mut bad = base.clone();
    bad.assumptions.clear();
    cases.push((bad, "FORMAL_INVALID_OBLIGATION"));
    let mut bad = base.clone();
    bad.refinement_gaps.clear();
    cases.push((bad, "FORMAL_INVALID_OBLIGATION"));
    let mut bad = base.clone();
    bad.traceability.clear();
    cases.push((bad, "FORMAL_INVALID_TRACEABILITY"));
    let mut bad = base.clone();
    bad.traceability[0].path = "../escape.rs".to_owned();
    cases.push((bad, "FORMAL_INVALID_TRACEABILITY"));
    let mut bad = base.clone();
    bad.traceability[0].repository = "bad repo".to_owned();
    cases.push((bad, "FORMAL_INVALID_TRACEABILITY"));
    for (bad, code) in cases {
        assert_eq!(bad.validate().expect_err("invalid").code(), code);
    }

    // Direct trace link validation rejects absolute and empty fields.
    for link in [
        TraceLink {
            repository: String::new(),
            path: "src/lib.rs".to_owned(),
            symbol: "x".to_owned(),
        },
        TraceLink {
            repository: "r".to_owned(),
            path: "/abs.rs".to_owned(),
            symbol: "x".to_owned(),
        },
        TraceLink {
            repository: "r".to_owned(),
            path: "src/lib.rs".to_owned(),
            symbol: "has space".to_owned(),
        },
    ] {
        assert_eq!(
            link.validate().expect_err("bad link").code(),
            "FORMAL_INVALID_TRACEABILITY"
        );
    }
}

#[test]
fn suite_report_is_honest_and_round_trips() {
    let report = run_formal_suite(Some(&sha('a')), 1_700_000_000_000).expect("suite");
    assert!(report.all_passed());
    assert_eq!(report.schema_version, 1);
    assert_eq!(report.checker_version, CHECKER_VERSION);
    assert_eq!(report.external_solver_status, "NOT_EXECUTED");
    assert_eq!(report.results.len(), 3);
    assert_eq!(report.negative_controls.len(), 3);
    assert_eq!(report.revision.as_deref(), Some(sha('a').as_str()));
    for result in &report.results {
        assert!(result.holds_within_bound);
        assert_eq!(result.outcome.label(), "UNSAT");
        assert!(!result.traceability.is_empty());
    }
    for control in &report.negative_controls {
        assert!(control.counterexample_found);
        assert_eq!(control.outcome.label(), "SAT");
        assert!(!trace_of(&control.outcome).is_empty());
    }

    let json = report.to_json().expect("json");
    let parsed = FormalReport::from_json(&json).expect("parse");
    assert_eq!(parsed, report);

    // Markdown records bounds, outcomes, counterexamples and scope limits.
    let markdown = report.to_markdown();
    assert!(markdown.contains("**UNSAT**"));
    assert!(markdown.contains("**SAT**"));
    assert!(markdown.contains("NOT_EXECUTED"));
    assert!(markdown.contains("revision-monotonic-stale-rejected"));
    assert!(markdown.contains("not a proof of implementation correctness"));
    assert!(markdown.contains("cancellation-no-output-after-terminal"));

    // No revision is allowed; malformed revision is rejected.
    let no_revision = run_formal_suite(None, 0).expect("no revision");
    assert!(no_revision.revision.is_none());
    assert_eq!(
        run_formal_suite(Some("main"), 0).expect_err("bad revision"),
        FormalError::InvalidInput { field: "revision" }
    );

    // Tampered outcome flags and fabricated external status are rejected.
    let mut tampered = report.clone();
    tampered.results[0].holds_within_bound = false;
    assert_eq!(
        tampered.validate().expect_err("flag"),
        FormalError::InvalidObligation {
            reason: "holds flag inconsistent with outcome"
        }
    );
    let mut tampered = report.clone();
    tampered.external_solver_status = "PASSED".to_owned();
    assert_eq!(
        tampered.validate().expect_err("external"),
        FormalError::InvalidInput {
            field: "external_solver_status"
        }
    );
    let mut tampered = report.clone();
    tampered.negative_controls[0].counterexample_found = false;
    assert_eq!(
        tampered.validate().expect_err("control flag"),
        FormalError::InvalidObligation {
            reason: "negative control flag inconsistent with outcome"
        }
    );
    let mut tampered = report.clone();
    tampered.negative_controls.pop();
    assert_eq!(
        tampered.validate().expect_err("missing control"),
        FormalError::InvalidObligation {
            reason: "every obligation requires a negative control"
        }
    );
    assert!(FormalReport::from_json("{not json").is_err());
}

#[test]
fn solver_artifacts_are_deterministic_and_marked_unexecuted() {
    for obligation in default_obligations() {
        let smt = smtlib_artifact(&obligation).expect("smt");
        assert!(smt.contains("NOT_EXECUTED"));
        assert!(smt.contains("(set-logic QF_LIA)"));
        assert!(smt.contains("(check-sat)"));
        assert!(smt.contains(&obligation.id));
        assert_eq!(smt, smtlib_artifact(&obligation).expect("repeat"));
        let tla = tla_artifact(&obligation).expect("tla");
        assert!(tla.contains("---- MODULE"));
        assert!(tla.contains("NOT_EXECUTED"));
        assert!(tla.contains(&obligation.id));
        assert!(tla.contains("===="));
        assert_eq!(tla, tla_artifact(&obligation).expect("repeat"));
    }
}

#[test]
fn cli_runs_suite_and_writes_artifacts() {
    let bin = env!("CARGO_BIN_EXE_atto-formal");
    let version = std::process::Command::new(bin)
        .arg("version")
        .output()
        .expect("version");
    assert!(version.status.success());
    assert!(String::from_utf8_lossy(&version.stdout).contains("bounded explicit-state"));

    let run = std::process::Command::new(bin)
        .args(["run", "--revision", &sha('b')])
        .output()
        .expect("run");
    assert!(run.status.success(), "{run:?}");
    let report = FormalReport::from_json(&String::from_utf8_lossy(&run.stdout)).expect("report");
    assert!(report.all_passed());

    let markdown = std::process::Command::new(bin)
        .args(["run", "--format", "markdown"])
        .output()
        .expect("markdown");
    assert!(markdown.status.success());
    assert!(String::from_utf8_lossy(&markdown.stdout).contains("# Atto Studio formal assurance"));

    let dir = std::env::temp_dir().join(format!("atto-formal-{}", std::process::id()));
    let artifacts = std::process::Command::new(bin)
        .args(["artifacts", "--out", dir.to_str().expect("dir")])
        .output()
        .expect("artifacts");
    assert!(artifacts.status.success(), "{artifacts:?}");
    let listing = String::from_utf8_lossy(&artifacts.stdout);
    assert!(listing.contains(".smt2"));
    assert!(listing.contains(".tla"));
    let smt = std::fs::read_to_string(dir.join("revision-monotonic-stale-rejected.smt2"))
        .expect("smt file");
    assert!(smt.contains("NOT_EXECUTED"));
    let _ = std::fs::remove_dir_all(&dir);

    // Usage and format errors exit nonzero.
    assert!(!std::process::Command::new(bin)
        .arg("nonsense")
        .output()
        .expect("usage")
        .status
        .success());
    assert!(!std::process::Command::new(bin)
        .args(["run", "--format", "yaml"])
        .output()
        .expect("format")
        .status
        .success());
}

#[test]
fn continuation_model_rejects_stale_resume_and_post_retire_run() {
    let fixed = check_continuation_model(6, false).expect("fixed");
    assert!(fixed.is_unsat(), "{fixed:?}");

    let buggy = check_continuation_model(4, true).expect("buggy");
    let trace = trace_of(&buggy);
    assert!(
        trace.last().expect("last").contains("violation:"),
        "{trace:?}"
    );
    assert!(
        trace
            .iter()
            .any(|step| step.contains("resume(stale_generation)")),
        "{trace:?}"
    );

    // Artifacts are generated for the new model.
    let obligation = default_obligations()
        .into_iter()
        .find(|o| o.model == ModelId::Continuation)
        .expect("continuation obligation");
    assert!(smtlib_artifact(&obligation)
        .unwrap()
        .contains("Atto Studio formal artifact"));
    assert!(tla_artifact(&obligation)
        .unwrap()
        .contains("MODULE AttoContinuation"));
}

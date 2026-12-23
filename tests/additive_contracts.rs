//! Additive contract tests: boundaries and negative cases not covered by
//! `tests/formal.rs`. Public API only.

use atto_studio_formal::{
    check_cancellation_model, check_model, check_permission_model, check_revision_model,
    default_obligations, run_formal_suite, smtlib_artifact, tla_artifact, CheckOutcome,
    FormalError, FormalReport, ModelId, Obligation, TraceLink, CHECKER_VERSION, MAX_BOUND,
    MAX_TRACEABILITY, REPORT_SCHEMA_VERSION,
};

fn sha(ch: char) -> String {
    std::iter::repeat(ch).take(40).collect()
}

fn valid_obligation() -> Obligation {
    default_obligations().into_iter().next().expect("default")
}

fn valid_link() -> TraceLink {
    TraceLink {
        repository: "atto-studio-collab.rs".to_owned(),
        path: "src/lib.rs".to_owned(),
        symbol: "Session::apply_with_revision".to_owned(),
    }
}

#[test]
fn bound_one_and_larger_fixed_bounds_are_boundaries() {
    // Bound 1 is the smallest legal bound: fixed models hold, every buggy
    // negative control already violates within a single transition.
    for (fixed, buggy) in [
        (
            check_revision_model(1, false).expect("revision fixed 1"),
            check_revision_model(1, true).expect("revision buggy 1"),
        ),
        (
            check_permission_model(1, false).expect("permission fixed 1"),
            check_permission_model(1, true).expect("permission buggy 1"),
        ),
        (
            check_cancellation_model(1, false).expect("cancellation fixed 1"),
            check_cancellation_model(1, true).expect("cancellation buggy 1"),
        ),
    ] {
        assert!(fixed.is_unsat(), "{fixed:?}");
        assert_eq!(fixed.label(), "UNSAT");
        assert_eq!(buggy.label(), "SAT");
        assert!(!buggy.is_unsat());
        match buggy {
            CheckOutcome::Sat { trace, detail, .. } => {
                assert!(!trace.is_empty());
                assert!(!detail.is_empty());
                assert!(trace.last().expect("last").contains("violation:"));
            }
            CheckOutcome::Unsat { .. } => panic!("buggy model must be SAT at bound 1"),
        }
    }

    // MAX_BOUND is legal for the cheapest model; permission/cancellation are
    // checked at a larger-than-default bound without enumerating 5^12.
    assert!(check_revision_model(MAX_BOUND, false)
        .expect("revision at max bound")
        .is_unsat());
    assert!(check_permission_model(7, false)
        .expect("permission at bound 7")
        .is_unsat());
    assert!(check_cancellation_model(7, false)
        .expect("cancellation at bound 7")
        .is_unsat());
    // One past the maximum is rejected for every model, via dispatch too.
    for model in ModelId::all() {
        assert_eq!(
            check_model(model, MAX_BOUND + 1, false).expect_err("over max"),
            FormalError::InvalidBound
        );
        assert_eq!(
            check_model(model, usize::MAX, false).expect_err("huge bound"),
            FormalError::InvalidBound
        );
    }
}

#[test]
fn model_id_parse_is_case_sensitive_and_round_trips() {
    assert_eq!(ModelId::all().len(), 4);
    assert_eq!(
        ModelId::all(),
        [
            ModelId::Revision,
            ModelId::Permission,
            ModelId::Cancellation,
            ModelId::Continuation
        ]
    );
    for model in ModelId::all() {
        assert_eq!(ModelId::parse(model.slug()).expect("parse slug"), model);
        assert_eq!(model.to_string(), model.slug());
    }
    for bad in [
        "",
        "Revision",
        "REVISION",
        "revision ",
        " revision",
        "rev",
        "cancel",
    ] {
        assert_eq!(
            ModelId::parse(bad).expect_err("bad model"),
            FormalError::InvalidObligation {
                reason: "unknown model id"
            },
            "{bad:?}"
        );
    }
    // Dispatch agrees with the direct entry points at a small bound.
    assert_eq!(
        check_model(ModelId::Revision, 2, true).expect("dispatch"),
        check_revision_model(2, true).expect("direct")
    );
    assert_eq!(
        check_model(ModelId::Permission, 2, true).expect("dispatch"),
        check_permission_model(2, true).expect("direct")
    );
    assert_eq!(
        check_model(ModelId::Cancellation, 2, true).expect("dispatch"),
        check_cancellation_model(2, true).expect("direct")
    );
}

#[test]
fn obligation_and_trace_link_length_boundaries() {
    // Id: 64 chars is the maximum, 65 is rejected; uppercase is rejected.
    let mut ok = valid_obligation();
    ok.id = "a".repeat(64);
    ok.validate().expect("64-char id");
    let mut bad = valid_obligation();
    bad.id = "a".repeat(65);
    assert_eq!(
        bad.validate().expect_err("65-char id").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    let mut bad = valid_obligation();
    bad.id = "UPPER".to_owned();
    assert_eq!(
        bad.validate().expect_err("uppercase id").code(),
        "FORMAL_INVALID_OBLIGATION"
    );

    // Property: 512 ok, 513 rejected; empty rejected.
    let mut ok = valid_obligation();
    ok.property = "p".repeat(512);
    ok.validate().expect("512-char property");
    let mut bad = valid_obligation();
    bad.property = "p".repeat(513);
    assert_eq!(
        bad.validate().expect_err("513-char property").code(),
        "FORMAL_INVALID_OBLIGATION"
    );

    // Assumption / gap entries: 256 ok, 257 rejected.
    let mut ok = valid_obligation();
    ok.assumptions = vec!["a".repeat(256)];
    ok.validate().expect("256-char assumption");
    let mut bad = valid_obligation();
    bad.assumptions = vec!["a".repeat(257)];
    assert_eq!(
        bad.validate().expect_err("257-char assumption").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    let mut bad = valid_obligation();
    bad.refinement_gaps = vec!["g".repeat(257)];
    assert_eq!(
        bad.validate().expect_err("257-char gap").code(),
        "FORMAL_INVALID_OBLIGATION"
    );

    // Bound at the maximum is legal; one past is InvalidBound.
    let mut ok = valid_obligation();
    ok.bound = MAX_BOUND;
    ok.validate().expect("max bound obligation");
    let mut bad = valid_obligation();
    bad.bound = MAX_BOUND + 1;
    assert_eq!(
        bad.validate().expect_err("over-max bound"),
        FormalError::InvalidBound
    );

    // Traceability count: MAX_TRACEABILITY ok, one more is LimitExceeded.
    let mut ok = valid_obligation();
    ok.traceability = vec![valid_link(); MAX_TRACEABILITY];
    ok.validate().expect("max traceability");
    let mut bad = valid_obligation();
    bad.traceability = vec![valid_link(); MAX_TRACEABILITY + 1];
    assert_eq!(
        bad.validate().expect_err("too many links"),
        FormalError::LimitExceeded {
            limit: MAX_TRACEABILITY
        }
    );

    // TraceLink field length: 160 ok, 161 rejected; backslash/control rejected.
    let mut link = valid_link();
    link.symbol = "s".repeat(160);
    link.validate().expect("160-char symbol");
    link.symbol = "s".repeat(161);
    assert_eq!(
        link.validate().expect_err("161-char symbol").code(),
        "FORMAL_INVALID_TRACEABILITY"
    );
    let mut link = valid_link();
    link.path = "src\\lib.rs".to_owned();
    assert_eq!(
        link.validate().expect_err("backslash path").code(),
        "FORMAL_INVALID_TRACEABILITY"
    );
    let mut link = valid_link();
    link.repository = "repo\tname".to_owned();
    assert_eq!(
        link.validate().expect_err("control char").code(),
        "FORMAL_INVALID_TRACEABILITY"
    );
}

#[test]
fn report_validation_rejects_tampering_and_accepts_external_prefix() {
    let report = run_formal_suite(None, 42).expect("suite");
    assert_eq!(report.generated_at_ms, 42);
    assert_eq!(report.schema_version, REPORT_SCHEMA_VERSION);
    assert!(report.revision.is_none());
    assert!(report.to_markdown().contains("unrecorded"));
    assert!(report.to_markdown().contains("42"));

    let mut bad = report.clone();
    bad.schema_version = REPORT_SCHEMA_VERSION + 1;
    assert_eq!(
        bad.validate().expect_err("schema").code(),
        "FORMAL_INVALID_INPUT"
    );
    let mut bad = report.clone();
    bad.checker_version = String::new();
    assert_eq!(
        bad.validate().expect_err("empty checker").code(),
        "FORMAL_INVALID_INPUT"
    );
    let mut bad = report.clone();
    bad.checker_version = "some other checker".to_owned();
    assert_eq!(
        bad.validate().expect_err("wrong checker").code(),
        "FORMAL_INVALID_INPUT"
    );
    // Revision must be exactly 40 lowercase hex chars.
    for bad_rev in [
        "A".repeat(40),
        "a".repeat(39),
        "a".repeat(41),
        "g".repeat(40),
    ] {
        let mut tampered = report.clone();
        tampered.revision = Some(bad_rev.clone());
        assert_eq!(
            tampered.validate().expect_err("bad revision").code(),
            "FORMAL_INVALID_INPUT",
            "{bad_rev}"
        );
    }
    let mut bad = report.clone();
    bad.results.clear();
    assert_eq!(
        bad.validate().expect_err("no results").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    let mut bad = report.clone();
    bad.negative_controls.clear();
    assert_eq!(
        bad.validate().expect_err("no controls").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    let mut bad = report.clone();
    bad.results.push(bad.results[0].clone());
    assert_eq!(
        bad.validate().expect_err("duplicate result").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    let mut bad = report.clone();
    bad.negative_controls.push(bad.negative_controls[0].clone());
    assert_eq!(
        bad.validate().expect_err("duplicate control").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    let mut bad = report.clone();
    bad.negative_controls[0].obligation_id = "no-such-obligation".to_owned();
    assert_eq!(
        bad.validate().expect_err("unknown control").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    // A SAT negative control with an empty trace is inconsistent.
    let mut bad = report.clone();
    if let CheckOutcome::Sat { trace, .. } = &mut bad.negative_controls[0].outcome {
        trace.clear();
    }
    assert_eq!(
        bad.validate().expect_err("empty trace").code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    // EXTERNAL: evidence is a legitimate alternative to NOT_EXECUTED.
    let mut ok = report.clone();
    ok.external_solver_status = "EXTERNAL:z3-4.13".to_owned();
    ok.validate().expect("external prefix accepted");
    let mut bad = report.clone();
    bad.external_solver_status = "external:z3".to_owned();
    assert_eq!(
        bad.validate().expect_err("lowercase external").code(),
        "FORMAL_INVALID_INPUT"
    );
    // to_json validates first; from_json rejects unknown fields and oversize.
    assert!(bad.to_json().is_err());
    let json = report.to_json().expect("json");
    let with_extra = json.replacen("{", "{\"extra\":1,", 1);
    assert!(FormalReport::from_json(&with_extra).is_err());
    assert!(FormalReport::from_json(&" ".repeat(4 * 1024 * 1024 + 1)).is_err());
}

#[test]
fn solver_artifacts_are_model_specific_and_reject_invalid_obligations() {
    let obligations = default_obligations();
    let smts: Vec<String> = obligations
        .iter()
        .map(|o| smtlib_artifact(o).expect("smt"))
        .collect();
    let tlas: Vec<String> = obligations
        .iter()
        .map(|o| tla_artifact(o).expect("tla"))
        .collect();
    assert_eq!(smts.len(), 4);
    assert!(smts[3].contains("cleaned") && smts[3].contains("(phase 0)"));
    assert!(smts[0].contains("revision") && smts[0].contains("(revision 0)"));
    assert!(smts[1].contains("role") && smts[1].contains("write_ok"));
    assert!(smts[2].contains("phase") && smts[2].contains("output"));
    assert_ne!(smts[0], smts[1]);
    assert_ne!(smts[1], smts[2]);
    assert!(tlas[0].contains("AttoRevision"));
    assert!(tlas[1].contains("AttoPermission"));
    assert!(tlas[2].contains("AttoCancellation"));
    assert!(tlas.iter().all(|t| t.contains("Bound ==")));
    // Artifacts embed the obligation's bound.
    assert!(smts[0].contains(&format!(
        "(define-fun bound () Int {})",
        obligations[0].bound
    )));

    let mut bad = valid_obligation();
    bad.bound = 0;
    assert_eq!(
        smtlib_artifact(&bad).expect_err("smt bad").code(),
        "FORMAL_INVALID_BOUND"
    );
    assert_eq!(
        tla_artifact(&bad).expect_err("tla bad").code(),
        "FORMAL_INVALID_BOUND"
    );
}

#[test]
fn error_codes_and_displays_are_stable() {
    assert_eq!(
        FormalError::InvalidInput { field: "x" }.code(),
        "FORMAL_INVALID_INPUT"
    );
    assert_eq!(FormalError::InvalidBound.code(), "FORMAL_INVALID_BOUND");
    assert_eq!(
        FormalError::InvalidObligation { reason: "r" }.code(),
        "FORMAL_INVALID_OBLIGATION"
    );
    assert_eq!(
        FormalError::InvalidTraceability { reason: "r" }.code(),
        "FORMAL_INVALID_TRACEABILITY"
    );
    assert_eq!(
        FormalError::LimitExceeded { limit: 3 }.code(),
        "FORMAL_LIMIT_EXCEEDED"
    );
    assert!(FormalError::InvalidBound
        .to_string()
        .contains("FORMAL_INVALID_BOUND"));
    assert!(FormalError::LimitExceeded { limit: 3 }
        .to_string()
        .contains("limit 3"));
    assert_eq!(
        CHECKER_VERSION,
        "atto-studio-formal bounded explicit-state checker 0.1 (not an SMT solver)"
    );
    assert_eq!(REPORT_SCHEMA_VERSION, 1);
    assert_eq!(MAX_BOUND, 12);
    assert_eq!(MAX_TRACEABILITY, 64);
}

#[test]
fn cli_rejects_missing_flag_values_and_bad_revisions() {
    let bin = env!("CARGO_BIN_EXE_atto-formal");
    let run = |args: &[&str]| {
        std::process::Command::new(bin)
            .args(args)
            .output()
            .expect("run cli")
    };
    assert!(!run(&["run", "--revision"]).status.success());
    assert!(!run(&["run", "--format"]).status.success());
    assert!(!run(&["artifacts"]).status.success());
    assert!(!run(&["artifacts", "--out"]).status.success());
    assert!(!run(&["run", "--revision", "not-a-sha"]).status.success());
    assert!(!run(&["run", "--revision", &"A".repeat(40)])
        .status
        .success());
    // A valid run with an explicit revision records it.
    let ok = run(&["run", "--revision", &sha('c')]);
    assert!(ok.status.success(), "{ok:?}");
    let report = FormalReport::from_json(&String::from_utf8_lossy(&ok.stdout)).expect("report");
    assert_eq!(report.revision.as_deref(), Some(sha('c').as_str()));
}

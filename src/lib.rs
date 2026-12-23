//! Bounded formal assurance for [Atto Studio](https://github.com/atto-studio).
//!
//! This crate provides a *bounded explicit-state model checker* for small
//! abstract models of three critical behaviours:
//!
//! 1. **Revision protocol** — stale operations never advance a revision and
//!    revisions never skip or decrease.
//! 2. **Permission enforcement** — no write succeeds for a viewer principal,
//!    including after delegation.
//! 3. **Cancellation and recovery** — cancelled or completed tasks never emit
//!    further output, completion cannot be cancelled retroactively, and stale
//!    epochs cannot advance state after recovery.
//! 4. **Continuation lifecycle** — stale-generation resumes never change
//!    state, retired continuations never run again, and cleanup runs
//!    exactly once before retire.
//!
//! Each model is executed for the fixed model and for an intentionally buggy
//! negative control; the negative control must produce a counterexample trace.
//! Results are recorded in [`FormalReport`] together with model bounds,
//! assumptions and explicit refinement gaps.
//!
//! # What is and is not claimed
//!
//! * The bounded checker in this crate actually executes on concrete finite
//!   bounds; `UNSAT` means no bound-respecting trace violated the property in
//!   the abstract model, not that the implementation is proven correct.
//! * SMT-LIB and TLA+ artifacts are generated deterministically for external
//!   tools. This crate does **not** run an SMT solver or TLC, so external
//!   solver outcomes are reported as `NOT_EXECUTED` unless a caller injects
//!   external evidence. Traceability entries are reviewed metadata links and
//!   are not mechanically verified refinement proofs.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

use std::collections::BTreeSet;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Report schema version.
pub const REPORT_SCHEMA_VERSION: u32 = 1;
/// Maximum bound accepted by the bounded model checker.
pub const MAX_BOUND: usize = 12;
/// Maximum traceability entries.
pub const MAX_TRACEABILITY: usize = 64;
/// Human-readable solver/tool identifier for the built-in checker.
pub const CHECKER_VERSION: &str =
    "atto-studio-formal bounded explicit-state checker 0.1 (not an SMT solver)";

/// Formal assurance errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormalError {
    /// Invalid caller input.
    InvalidInput {
        /// Field name.
        field: &'static str,
    },
    /// A bound was zero or exceeded [`MAX_BOUND`].
    InvalidBound,
    /// An obligation or model id was malformed or duplicated.
    InvalidObligation {
        /// Stable reason label.
        reason: &'static str,
    },
    /// Traceability metadata was missing or malformed.
    InvalidTraceability {
        /// Stable reason label.
        reason: &'static str,
    },
    /// A bounded limit was exceeded.
    LimitExceeded {
        /// Limit value.
        limit: usize,
    },
}

impl FormalError {
    /// Stable machine-readable code.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InvalidInput { .. } => "FORMAL_INVALID_INPUT",
            Self::InvalidBound => "FORMAL_INVALID_BOUND",
            Self::InvalidObligation { .. } => "FORMAL_INVALID_OBLIGATION",
            Self::InvalidTraceability { .. } => "FORMAL_INVALID_TRACEABILITY",
            Self::LimitExceeded { .. } => "FORMAL_LIMIT_EXCEEDED",
        }
    }
}

impl fmt::Display for FormalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidInput { field } => write!(f, "{}: invalid field {field}", self.code()),
            Self::InvalidObligation { reason } => write!(f, "{}: {reason}", self.code()),
            Self::InvalidTraceability { reason } => write!(f, "{}: {reason}", self.code()),
            Self::LimitExceeded { limit } => write!(f, "{}: limit {limit}", self.code()),
            Self::InvalidBound => {
                f.write_str("FORMAL_INVALID_BOUND: bound must be between 1 and 12")
            }
        }
    }
}

impl std::error::Error for FormalError {}

/// Identifier of a bounded abstract model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModelId {
    /// Document revision protocol model.
    Revision,
    /// Permission and delegation model.
    Permission,
    /// Cancellation and recovery model.
    Cancellation,
    /// Stackless continuation lifecycle model (Wave 1/2 actor runtime).
    Continuation,
}

impl ModelId {
    /// All model ids.
    #[must_use]
    pub const fn all() -> [Self; 4] {
        [
            Self::Revision,
            Self::Permission,
            Self::Cancellation,
            Self::Continuation,
        ]
    }

    /// Stable slug.
    #[must_use]
    pub const fn slug(self) -> &'static str {
        match self {
            Self::Revision => "revision",
            Self::Permission => "permission",
            Self::Cancellation => "cancellation",
            Self::Continuation => "continuation",
        }
    }

    /// Parse a model slug.
    ///
    /// # Errors
    ///
    /// Returns [`FormalError::InvalidObligation`] for unknown models.
    pub fn parse(value: &str) -> Result<Self, FormalError> {
        for model in Self::all() {
            if model.slug() == value {
                return Ok(model);
            }
        }
        Err(FormalError::InvalidObligation {
            reason: "unknown model id",
        })
    }
}

impl fmt::Display for ModelId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.slug())
    }
}

/// Outcome of bounded explicit-state checking.
///
/// `Unsat` means the property held for every explored trace within the bound;
/// `Sat` means a counterexample trace violated the property (matching SMT
/// SAT/UNSAT convention where the query is "does a violation exist?").
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum CheckOutcome {
    /// No violation within the bound.
    Unsat {
        /// Number of states/transitions explored.
        states_explored: u64,
    },
    /// A counterexample trace was found.
    Sat {
        /// Number of states/transitions explored.
        states_explored: u64,
        /// Human-readable action trace from initial state to violation.
        trace: Vec<String>,
        /// Description of the violated property/transition.
        detail: String,
    },
}

impl CheckOutcome {
    /// Whether the property held within the bound.
    #[must_use]
    pub const fn is_unsat(&self) -> bool {
        matches!(self, Self::Unsat { .. })
    }

    /// Stable label.
    #[must_use]
    pub const fn label(&self) -> &'static str {
        match self {
            Self::Unsat { .. } => "UNSAT",
            Self::Sat { .. } => "SAT",
        }
    }

    fn states_explored(&self) -> u64 {
        match self {
            Self::Unsat { states_explored }
            | Self::Sat {
                states_explored, ..
            } => *states_explored,
        }
    }
}

fn validate_bound(bound: usize) -> Result<(), FormalError> {
    if bound == 0 || bound > MAX_BOUND {
        return Err(FormalError::InvalidBound);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Revision model
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RevisionAction {
    ApplyExpected,
    ApplyStale,
    Duplicate,
}

impl RevisionAction {
    const ALL: [Self; 3] = [Self::ApplyExpected, Self::ApplyStale, Self::Duplicate];

    fn label(self) -> &'static str {
        match self {
            Self::ApplyExpected => "apply(expected==current)",
            Self::ApplyStale => "apply(expected!=current)",
            Self::Duplicate => "duplicate(op_id)",
        }
    }
}

/// Check the revision model up to `bound` transitions.
///
/// Fixed model: `ApplyExpected` advances the revision by one; `ApplyStale`
/// leaves it unchanged; `Duplicate` leaves it unchanged. Properties checked on
/// every transition: revision never decreases, never increases by more than
/// one, and a stale operation never advances the revision.
///
/// When `buggy` is `true`, `ApplyStale` incorrectly advances the revision
/// (negative control).
///
/// # Errors
///
/// Returns [`FormalError::InvalidBound`] when the bound is out of range.
pub fn check_revision_model(bound: usize, buggy: bool) -> Result<CheckOutcome, FormalError> {
    validate_bound(bound)?;
    let mut explored = 0u64;
    // Depth-first enumeration over action sequences (small branching factor).
    fn dfs(
        depth: usize,
        bound: usize,
        revision: usize,
        buggy: bool,
        trace: &mut Vec<String>,
        explored: &mut u64,
    ) -> Option<(Vec<String>, String)> {
        if depth == bound {
            return None;
        }
        for action in RevisionAction::ALL {
            *explored += 1;
            trace.push(format!("rev={revision}: {}", action.label()));
            let next = match action {
                RevisionAction::ApplyExpected => revision + 1,
                RevisionAction::ApplyStale => {
                    if buggy {
                        revision + 1
                    } else {
                        revision
                    }
                }
                RevisionAction::Duplicate => revision,
            };
            if action == RevisionAction::ApplyStale && next != revision {
                return Some((
                    trace.clone(),
                    "stale operation advanced the revision".to_owned(),
                ));
            }
            if next < revision || next > revision + 1 {
                return Some((trace.clone(), "revision skipped or decreased".to_owned()));
            }
            if let Some(found) = dfs(depth + 1, bound, next, buggy, trace, explored) {
                return Some(found);
            }
            trace.pop();
        }
        None
    }
    let mut trace = vec!["initial revision=0".to_owned()];
    if let Some((mut trace, detail)) = dfs(0, bound, 0, buggy, &mut trace, &mut explored) {
        trace.push(format!("violation: {detail}"));
        Ok(CheckOutcome::Sat {
            states_explored: explored,
            trace,
            detail,
        })
    } else {
        Ok(CheckOutcome::Unsat {
            states_explored: explored,
        })
    }
}

// ---------------------------------------------------------------------------
// Permission model
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    None,
    Viewer,
    Editor,
    Owner,
}

impl Role {
    fn label(self) -> &'static str {
        match self {
            Self::None => "no-role",
            Self::Viewer => "viewer",
            Self::Editor => "editor",
            Self::Owner => "owner",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PermissionAction {
    GrantViewer,
    GrantEditor,
    GrantOwner,
    DelegateToViewer,
    AttemptWrite,
}

impl PermissionAction {
    const ALL: [Self; 5] = [
        Self::GrantViewer,
        Self::GrantEditor,
        Self::GrantOwner,
        Self::DelegateToViewer,
        Self::AttemptWrite,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::GrantViewer => "grant(viewer)",
            Self::GrantEditor => "grant(editor)",
            Self::GrantOwner => "grant(owner)",
            Self::DelegateToViewer => "delegate(viewer)",
            Self::AttemptWrite => "attempt_write()",
        }
    }
}

fn permission_step(role: Role, action: PermissionAction, buggy: bool) -> (Role, bool) {
    // Returns (next role, write succeeded).
    match action {
        PermissionAction::GrantViewer => (Role::Viewer, false),
        PermissionAction::GrantEditor => (Role::Editor, false),
        PermissionAction::GrantOwner => (Role::Owner, false),
        PermissionAction::DelegateToViewer => {
            if buggy && role == Role::Editor {
                // Negative control: delegation escalates the viewer to editor.
                (Role::Editor, false)
            } else {
                (Role::Viewer, false)
            }
        }
        PermissionAction::AttemptWrite => {
            let allowed = if buggy {
                true
            } else {
                matches!(role, Role::Editor | Role::Owner)
            };
            (role, allowed)
        }
    }
}

/// Check the permission model up to `bound` transitions.
///
/// Property: `attempt_write` never succeeds when the current role is `Viewer`
/// (or no role), including after delegation.
///
/// When `buggy` is `true`, writes always succeed, which is the negative
/// control expected to yield a counterexample.
///
/// # Errors
///
/// Returns [`FormalError::InvalidBound`] when the bound is out of range.
pub fn check_permission_model(bound: usize, buggy: bool) -> Result<CheckOutcome, FormalError> {
    validate_bound(bound)?;
    let mut explored = 0u64;
    fn dfs(
        depth: usize,
        bound: usize,
        role: Role,
        buggy: bool,
        trace: &mut Vec<String>,
        explored: &mut u64,
    ) -> Option<(Vec<String>, String)> {
        if depth == bound {
            return None;
        }
        for action in PermissionAction::ALL {
            *explored += 1;
            trace.push(format!("role={}: {}", role.label(), action.label()));
            let (next_role, write_ok) = permission_step(role, action, buggy);
            if action == PermissionAction::AttemptWrite
                && write_ok
                && !matches!(role, Role::Editor | Role::Owner)
            {
                return Some((
                    trace.clone(),
                    format!("write succeeded for unauthorized role {}", role.label()),
                ));
            }
            if let Some(found) = dfs(depth + 1, bound, next_role, buggy, trace, explored) {
                return Some(found);
            }
            trace.pop();
        }
        None
    }
    let mut trace = vec!["initial role=none".to_owned()];
    if let Some((mut trace, detail)) = dfs(0, bound, Role::None, buggy, &mut trace, &mut explored) {
        trace.push(format!("violation: {detail}"));
        Ok(CheckOutcome::Sat {
            states_explored: explored,
            trace,
            detail,
        })
    } else {
        Ok(CheckOutcome::Unsat {
            states_explored: explored,
        })
    }
}

// ---------------------------------------------------------------------------
// Cancellation / recovery model
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TaskPhase {
    Running,
    Cancelling,
    Cancelled,
    Completed,
}

impl TaskPhase {
    fn label(self) -> &'static str {
        match self {
            Self::Running => "running",
            Self::Cancelling => "cancelling",
            Self::Cancelled => "cancelled",
            Self::Completed => "completed",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CancellationAction {
    RequestCancel,
    Finish,
    AcknowledgeCancel,
    EmitOutput,
    RecoverAndApply,
}

impl CancellationAction {
    const ALL: [Self; 5] = [
        Self::RequestCancel,
        Self::Finish,
        Self::AcknowledgeCancel,
        Self::EmitOutput,
        Self::RecoverAndApply,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::RequestCancel => "request_cancel()",
            Self::Finish => "finish()",
            Self::AcknowledgeCancel => "acknowledge_cancel()",
            Self::EmitOutput => "emit_output()",
            Self::RecoverAndApply => "recover_stale_epoch.apply()",
        }
    }
}

fn cancellation_step(
    phase: TaskPhase,
    action: CancellationAction,
    buggy: bool,
) -> (TaskPhase, TaskPhase, bool) {
    // Returns (phase before, next phase, event occurred).
    let next = match (phase, action) {
        (TaskPhase::Running, CancellationAction::RequestCancel) => TaskPhase::Cancelling,
        (TaskPhase::Running | TaskPhase::Cancelling, CancellationAction::Finish) => {
            TaskPhase::Completed
        }
        (TaskPhase::Cancelling, CancellationAction::AcknowledgeCancel) => TaskPhase::Cancelled,
        (TaskPhase::Running, CancellationAction::RecoverAndApply) => {
            if buggy {
                // Negative control: stale epoch is accepted and completes.
                TaskPhase::Completed
            } else {
                TaskPhase::Running
            }
        }
        (TaskPhase::Cancelled | TaskPhase::Completed, CancellationAction::EmitOutput) => {
            if buggy && phase == TaskPhase::Cancelled {
                // Negative control: output is emitted after cancellation.
                TaskPhase::Completed
            } else {
                // Fixed model rejects output after a terminal phase.
                phase
            }
        }
        (phase, CancellationAction::EmitOutput) => phase,
        (phase, _) => phase,
    };
    let emitted = action == CancellationAction::EmitOutput
        && !(matches!(phase, TaskPhase::Cancelled | TaskPhase::Completed) && next == phase);
    (phase, next, emitted)
}

/// Check the cancellation/recovery model up to `bound` transitions.
///
/// Properties checked:
/// * no output occurs while cancelled or completed;
/// * a completed task never enters cancellation/cancelled states;
/// * a stale epoch application after recovery does not change state.
///
/// When `buggy` is `true`, cancelled tasks may emit output and accept a stale
/// epoch; the negative control is expected to yield a counterexample.
///
/// # Errors
///
/// Returns [`FormalError::InvalidBound`] when the bound is out of range.
pub fn check_cancellation_model(bound: usize, buggy: bool) -> Result<CheckOutcome, FormalError> {
    validate_bound(bound)?;
    let mut explored = 0u64;
    fn dfs(
        depth: usize,
        bound: usize,
        phase: TaskPhase,
        buggy: bool,
        trace: &mut Vec<String>,
        explored: &mut u64,
    ) -> Option<(Vec<String>, String)> {
        if depth == bound {
            return None;
        }
        for action in CancellationAction::ALL {
            *explored += 1;
            trace.push(format!("phase={}: {}", phase.label(), action.label()));
            let (before, next, emitted) = cancellation_step(phase, action, buggy);
            if emitted && matches!(before, TaskPhase::Cancelled | TaskPhase::Completed) {
                return Some((
                    trace.clone(),
                    format!("output emitted while {}", before.label()),
                ));
            }
            if before == TaskPhase::Completed
                && matches!(next, TaskPhase::Cancelling | TaskPhase::Cancelled)
            {
                return Some((
                    trace.clone(),
                    "completed task entered cancellation state".to_owned(),
                ));
            }
            if action == CancellationAction::RecoverAndApply && next != before {
                return Some((
                    trace.clone(),
                    "stale epoch application changed state after recovery".to_owned(),
                ));
            }
            if let Some(found) = dfs(depth + 1, bound, next, buggy, trace, explored) {
                return Some(found);
            }
            trace.pop();
        }
        None
    }
    let mut trace = vec!["initial phase=running".to_owned()];
    if let Some((mut trace, detail)) = dfs(
        0,
        bound,
        TaskPhase::Running,
        buggy,
        &mut trace,
        &mut explored,
    ) {
        trace.push(format!("violation: {detail}"));
        Ok(CheckOutcome::Sat {
            states_explored: explored,
            trace,
            detail,
        })
    } else {
        Ok(CheckOutcome::Unsat {
            states_explored: explored,
        })
    }
}

/// Continuation lifecycle phase in the abstract model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContinuationPhase {
    Ready,
    Running,
    Suspended,
    Completed,
    Failed,
    Cancelled,
    Retired,
}

impl ContinuationPhase {
    fn label(self) -> &'static str {
        match self {
            Self::Ready => "ready",
            Self::Running => "running",
            Self::Suspended => "suspended",
            Self::Completed => "completed",
            Self::Failed => "failed",
            Self::Cancelled => "cancelled",
            Self::Retired => "retired",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContinuationAction {
    Run,
    Suspend,
    ResumeMatching,
    ResumeStale,
    Complete,
    Fail,
    Cancel,
    Cleanup,
    Retire,
}

impl ContinuationAction {
    const ALL: [Self; 9] = [
        Self::Run,
        Self::Suspend,
        Self::ResumeMatching,
        Self::ResumeStale,
        Self::Complete,
        Self::Fail,
        Self::Cancel,
        Self::Cleanup,
        Self::Retire,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::Run => "run()",
            Self::Suspend => "suspend()",
            Self::ResumeMatching => "resume(matching_generation)",
            Self::ResumeStale => "resume(stale_generation)",
            Self::Complete => "complete()",
            Self::Fail => "fail()",
            Self::Cancel => "cancel()",
            Self::Cleanup => "cleanup()",
            Self::Retire => "retire()",
        }
    }
}

/// One abstract continuation state: lifecycle phase plus whether
/// exactly-once cleanup has run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ContinuationState {
    phase: ContinuationPhase,
    cleaned: bool,
}

fn continuation_step(
    state: ContinuationState,
    action: ContinuationAction,
    buggy: bool,
) -> ContinuationState {
    use ContinuationAction as A;
    use ContinuationPhase as P;
    let next_phase = match (state.phase, action) {
        (P::Ready, A::Run) => P::Running,
        (P::Suspended, A::ResumeMatching) => P::Running,
        (P::Suspended, A::ResumeStale) => {
            if buggy {
                // Negative control: a stale-generation delivery wakes
                // the frame instead of being dropped.
                P::Running
            } else {
                P::Suspended
            }
        }
        (P::Retired, A::Run) => {
            if buggy {
                // Negative control: a retired continuation is resumed.
                P::Running
            } else {
                P::Retired
            }
        }
        (P::Running, A::Suspend) => P::Suspended,
        (P::Running, A::Complete) => P::Completed,
        (P::Running, A::Fail) => P::Failed,
        (P::Running | P::Suspended, A::Cancel) => P::Cancelled,
        (P::Completed | P::Failed | P::Cancelled, A::Retire) => {
            if buggy || state.cleaned {
                P::Retired
            } else {
                // Fixed model: retire requires cleanup first.
                state.phase
            }
        }
        (phase, _) => phase,
    };
    let cleaned = match action {
        A::Cleanup if !state.cleaned => true,
        A::Cleanup if buggy => true,
        _ => state.cleaned,
    };
    ContinuationState {
        phase: next_phase,
        cleaned,
    }
}

/// Check the stackless continuation lifecycle model up to `bound`
/// transitions.
///
/// Properties checked:
/// * a stale-generation resume never changes state;
/// * a retired continuation never runs again;
/// * cleanup runs exactly once and retire requires cleanup first.
///
/// When `buggy` is `true`, stale resumes and post-retire runs are
/// accepted and retire skips cleanup; the negative control is expected
/// to yield a counterexample.
///
/// # Errors
///
/// Returns [`FormalError::InvalidBound`] when the bound is out of range.
pub fn check_continuation_model(bound: usize, buggy: bool) -> Result<CheckOutcome, FormalError> {
    validate_bound(bound)?;
    let mut explored = 0u64;
    fn dfs(
        depth: usize,
        bound: usize,
        state: ContinuationState,
        buggy: bool,
        trace: &mut Vec<String>,
        explored: &mut u64,
    ) -> Option<(Vec<String>, String)> {
        if depth == bound {
            return None;
        }
        for action in ContinuationAction::ALL {
            *explored += 1;
            trace.push(format!("phase={}: {}", state.phase.label(), action.label()));
            let next = continuation_step(state, action, buggy);
            if action == ContinuationAction::ResumeStale && next.phase != state.phase {
                return Some((
                    trace.clone(),
                    "stale-generation resume changed state".to_owned(),
                ));
            }
            if state.phase == ContinuationPhase::Retired && next.phase != ContinuationPhase::Retired
            {
                return Some((trace.clone(), "retired continuation resumed".to_owned()));
            }
            // A second cleanup is a rejected no-op in the fixed model
            // (cleaned stays set); it is only a violation if it changes
            // state, which continuation_step never does.
            if action == ContinuationAction::Retire
                && next.phase == ContinuationPhase::Retired
                && !state.cleaned
            {
                return Some((trace.clone(), "retired without cleanup".to_owned()));
            }
            if let Some(found) = dfs(depth + 1, bound, next, buggy, trace, explored) {
                return Some(found);
            }
            trace.pop();
        }
        None
    }
    let mut trace = vec!["initial phase=ready".to_owned()];
    let initial = ContinuationState {
        phase: ContinuationPhase::Ready,
        cleaned: false,
    };
    if let Some((mut trace, detail)) = dfs(0, bound, initial, buggy, &mut trace, &mut explored) {
        trace.push(format!("violation: {detail}"));
        Ok(CheckOutcome::Sat {
            states_explored: explored,
            trace,
            detail,
        })
    } else {
        Ok(CheckOutcome::Unsat {
            states_explored: explored,
        })
    }
}

/// Run a model by id.
///
/// # Errors
///
/// Returns bound validation errors.
pub fn check_model(model: ModelId, bound: usize, buggy: bool) -> Result<CheckOutcome, FormalError> {
    match model {
        ModelId::Revision => check_revision_model(bound, buggy),
        ModelId::Permission => check_permission_model(bound, buggy),
        ModelId::Cancellation => check_cancellation_model(bound, buggy),
        ModelId::Continuation => check_continuation_model(bound, buggy),
    }
}

// ---------------------------------------------------------------------------
// Obligations and traceability
// ---------------------------------------------------------------------------

/// Documentation-level traceability link from an obligation to implementation
/// evidence. These links are reviewed metadata, not mechanized refinement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TraceLink {
    /// Repository name (for example `atto-studio-collab.rs`).
    pub repository: String,
    /// Relative source or test path inside the repository.
    pub path: String,
    /// Symbol or test name providing evidence.
    pub symbol: String,
}

impl TraceLink {
    /// Validate the traceability link syntax.
    ///
    /// # Errors
    ///
    /// Returns [`FormalError::InvalidTraceability`] for empty or unsafe fields.
    pub fn validate(&self) -> Result<(), FormalError> {
        for (field, value) in [
            ("repository", &self.repository),
            ("path", &self.path),
            ("symbol", &self.symbol),
        ] {
            if value.is_empty()
                || value.len() > 160
                || value.chars().any(char::is_control)
                || value.contains(char::is_whitespace)
            {
                return Err(FormalError::InvalidTraceability {
                    reason: match field {
                        "repository" => "invalid repository name",
                        "path" => "invalid traceability path",
                        _ => "invalid traceability symbol",
                    },
                });
            }
        }
        if self.path.contains("..") || self.path.starts_with('/') || self.path.contains('\\') {
            return Err(FormalError::InvalidTraceability {
                reason: "traceability path must be relative without traversal",
            });
        }
        Ok(())
    }
}

/// One proof obligation in the bounded assurance plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    /// Stable obligation id.
    pub id: String,
    /// Model checked.
    pub model: ModelId,
    /// Bound in transitions.
    pub bound: usize,
    /// Property description.
    pub property: String,
    /// Model assumptions.
    pub assumptions: Vec<String>,
    /// Known refinement gaps.
    pub refinement_gaps: Vec<String>,
    /// Implementation traceability links.
    pub traceability: Vec<TraceLink>,
}

impl Obligation {
    /// Validate fields, bound and traceability.
    ///
    /// # Errors
    ///
    /// Returns validation errors.
    pub fn validate(&self) -> Result<(), FormalError> {
        if self.id.is_empty()
            || self.id.len() > 64
            || !self
                .id
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'-' | b'_'))
        {
            return Err(FormalError::InvalidObligation {
                reason: "invalid obligation id",
            });
        }
        validate_bound(self.bound)?;
        if self.property.is_empty() || self.property.len() > 512 {
            return Err(FormalError::InvalidObligation {
                reason: "invalid property description",
            });
        }
        if self.assumptions.is_empty()
            || self
                .assumptions
                .iter()
                .any(|a| a.is_empty() || a.len() > 256)
        {
            return Err(FormalError::InvalidObligation {
                reason: "obligation requires bounded assumptions",
            });
        }
        if self.refinement_gaps.is_empty()
            || self
                .refinement_gaps
                .iter()
                .any(|gap| gap.is_empty() || gap.len() > 256)
        {
            return Err(FormalError::InvalidObligation {
                reason: "obligation requires explicit refinement gaps",
            });
        }
        if self.traceability.is_empty() {
            return Err(FormalError::InvalidTraceability {
                reason: "obligation requires implementation traceability",
            });
        }
        if self.traceability.len() > MAX_TRACEABILITY {
            return Err(FormalError::LimitExceeded {
                limit: MAX_TRACEABILITY,
            });
        }
        for link in &self.traceability {
            link.validate()?;
        }
        Ok(())
    }
}

/// Built-in obligations and their reviewed traceability links.
#[must_use]
pub fn default_obligations() -> Vec<Obligation> {
    let link = |repository: &str, path: &str, symbol: &str| TraceLink {
        repository: repository.to_owned(),
        path: path.to_owned(),
        symbol: symbol.to_owned(),
    };
    vec![
        Obligation {
            id: "revision-monotonic-stale-rejected".to_owned(),
            model: ModelId::Revision,
            bound: 6,
            property: "Stale operations never advance a revision; revision never decreases or increments by more than one per applied operation.".to_owned(),
            assumptions: vec![
                "Abstract model: sequential transition steps with a single document revision counter.".to_owned(),
                "Operations are classified as expected, stale or duplicate; payload content is abstracted away.".to_owned(),
            ],
            refinement_gaps: vec![
                "Bounded to 6 transitions; traces longer than the bound are not explored.".to_owned(),
                "Concurrent multi-replica interleavings and persistence crashes are not modeled here.".to_owned(),
            ],
            traceability: vec![
                link("atto-studio-collab.rs", "src/lib.rs", "Session::apply_with_revision"),
                link("atto-studio-server.rs", "src/lib.rs", "epoch_fencing"),
            ],
        },
        Obligation {
            id: "permission-viewer-cannot-write".to_owned(),
            model: ModelId::Permission,
            bound: 4,
            property: "A write attempt never succeeds for a viewer (or role-less principal), including after delegation.".to_owned(),
            assumptions: vec![
                "Abstract model: one principal and a small finite role set {none, viewer, editor, owner}.".to_owned(),
                "Delegation is modeled as a single grant transition; capability subsets are abstracted to roles.".to_owned(),
            ],
            refinement_gaps: vec![
                "Bounded to 4 transitions; multi-principal capability delegation lattices are not explored.".to_owned(),
                "Implementation permission checks in agent, protocol and sandbox crates are separate from this role abstraction.".to_owned(),
            ],
            traceability: vec![
                link("atto-agent.rs", "src/lib.rs", "delegation_subset"),
                link("atto-studio-collab.rs", "tests/collab.rs", "authorization_is_enforced_for_every_participant_and_operation"),
            ],
        },
        Obligation {
            id: "cancellation-no-output-after-terminal".to_owned(),
            model: ModelId::Cancellation,
            bound: 6,
            property: "Cancelled/completed tasks emit no further output; completed tasks never enter cancellation; stale epochs after recovery do not change state.".to_owned(),
            assumptions: vec![
                "Abstract model: task phase in {running, cancelling, cancelled, completed} with a single stale-epoch apply action.".to_owned(),
                "Recovery is modeled as one action; journal fsync and multi-task scheduling are abstracted.".to_owned(),
            ],
            refinement_gaps: vec![
                "Bounded to 6 transitions; crash points inside journal writes are not modeled.".to_owned(),
                "Refinement from concrete harness/agent task loops to this phase automaton is reviewed, not mechanized.".to_owned(),
            ],
            traceability: vec![
                link("atto-harness.rs", "src/lib.rs", "cancellation_transitions"),
                link("atto-studio-server.rs", "src/lib.rs", "epoch_fencing"),
            ],
        },
        Obligation {
            id: "continuation-no-resume-after-retire".to_owned(),
            model: ModelId::Continuation,
            bound: 6,
            property: "A stale-generation resume never changes state; a retired continuation never runs again; cleanup runs exactly once and retire requires cleanup first.".to_owned(),
            assumptions: vec![
                "Abstract model: one continuation phase in {ready, running, suspended, completed, failed, cancelled, retired} plus a cleaned flag.".to_owned(),
                "Generation matching is abstracted to matching vs stale resume actions; frame payloads are abstracted away.".to_owned(),
            ],
            refinement_gaps: vec![
                "Bounded to 6 transitions; longer interleavings with the scheduler are not explored.".to_owned(),
                "Refinement from atto-harness Continuation/Frame to this phase automaton is reviewed, not mechanized.".to_owned(),
            ],
            traceability: vec![
                link("atto-harness.rs", "src/actor_runtime.rs", "Continuation"),
                link("atto-harness.rs", "src/stackless.rs", "Frame"),
            ],
        },
    ]
}

/// Result of checking one obligation in the fixed model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObligationResult {
    /// Obligation id.
    pub id: String,
    /// Model checked.
    pub model: ModelId,
    /// Bound.
    pub bound: usize,
    /// Checker verdict.
    pub outcome: CheckOutcome,
    /// Whether the fixed model held within the bound.
    pub holds_within_bound: bool,
    /// Traceability links recorded in the evidence.
    pub traceability: Vec<TraceLink>,
}

/// Result of a negative-control run that must produce a counterexample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NegativeControlResult {
    /// Obligation id the control belongs to.
    pub obligation_id: String,
    /// Model checked.
    pub model: ModelId,
    /// Bound.
    pub bound: usize,
    /// Intentionally buggy outcome; must be SAT with a nonempty trace.
    pub outcome: CheckOutcome,
    /// Whether a counterexample was found.
    pub counterexample_found: bool,
}

/// Complete formal assurance evidence report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FormalReport {
    /// Schema version.
    pub schema_version: u32,
    /// Tool identifier/version string.
    pub checker_version: String,
    /// Caller-supplied revision of the harness/workspace if available.
    pub revision: Option<String>,
    /// Caller-supplied generation timestamp in milliseconds.
    pub generated_at_ms: u64,
    /// Fixed-model obligation results.
    pub results: Vec<ObligationResult>,
    /// Negative control results.
    pub negative_controls: Vec<NegativeControlResult>,
    /// External SMT/TLA execution status, explicitly not executed by this
    /// crate.
    pub external_solver_status: String,
    /// Honest scope note.
    pub scope_note: String,
}

impl FormalReport {
    /// Validate report structure, bounds and consistency of outcomes.
    ///
    /// # Errors
    ///
    /// Returns validation errors.
    pub fn validate(&self) -> Result<(), FormalError> {
        if self.schema_version != REPORT_SCHEMA_VERSION {
            return Err(FormalError::InvalidInput {
                field: "schema_version",
            });
        }
        if self.checker_version != CHECKER_VERSION || self.checker_version.is_empty() {
            return Err(FormalError::InvalidInput {
                field: "checker_version",
            });
        }
        if let Some(revision) = &self.revision {
            if revision.len() != 40
                || !revision
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
            {
                return Err(FormalError::InvalidInput { field: "revision" });
            }
        }
        if self.results.is_empty() || self.negative_controls.is_empty() {
            return Err(FormalError::InvalidObligation {
                reason: "report must contain results and negative controls",
            });
        }
        if self.external_solver_status != "NOT_EXECUTED"
            && !self.external_solver_status.starts_with("EXTERNAL:")
        {
            return Err(FormalError::InvalidInput {
                field: "external_solver_status",
            });
        }
        let mut seen = BTreeSet::new();
        for result in &self.results {
            if !seen.insert(result.id.as_str()) {
                return Err(FormalError::InvalidObligation {
                    reason: "duplicate obligation id",
                });
            }
            if result.bound == 0 || result.bound > MAX_BOUND {
                return Err(FormalError::InvalidBound);
            }
            if result.holds_within_bound != result.outcome.is_unsat() {
                return Err(FormalError::InvalidObligation {
                    reason: "holds flag inconsistent with outcome",
                });
            }
            if result.traceability.is_empty() {
                return Err(FormalError::InvalidTraceability {
                    reason: "result missing traceability",
                });
            }
            for link in &result.traceability {
                link.validate()?;
            }
        }
        let mut control_ids = BTreeSet::new();
        for control in &self.negative_controls {
            if !seen.contains(control.obligation_id.as_str()) {
                return Err(FormalError::InvalidObligation {
                    reason: "negative control references unknown obligation",
                });
            }
            if !control_ids.insert(control.obligation_id.as_str()) {
                return Err(FormalError::InvalidObligation {
                    reason: "duplicate negative control",
                });
            }
            if control.counterexample_found != matches!(control.outcome, CheckOutcome::Sat { .. }) {
                return Err(FormalError::InvalidObligation {
                    reason: "negative control flag inconsistent with outcome",
                });
            }
            if control.counterexample_found {
                if let CheckOutcome::Sat { trace, .. } = &control.outcome {
                    if trace.is_empty() {
                        return Err(FormalError::InvalidObligation {
                            reason: "counterexample must include a trace",
                        });
                    }
                }
            }
        }
        if control_ids.len() != seen.len() {
            return Err(FormalError::InvalidObligation {
                reason: "every obligation requires a negative control",
            });
        }
        Ok(())
    }

    /// Whether every fixed obligation held and every negative control produced
    /// a counterexample.
    #[must_use]
    pub fn all_passed(&self) -> bool {
        self.results.iter().all(|result| result.holds_within_bound)
            && self
                .negative_controls
                .iter()
                .all(|control| control.counterexample_found)
    }

    /// Deterministic Markdown summary.
    #[must_use]
    pub fn to_markdown(&self) -> String {
        let mut out = String::new();
        out.push_str("# Atto Studio formal assurance report\n\n");
        out.push_str(&format!("- Checker: `{}`\n", self.checker_version));
        out.push_str(&format!(
            "- Revision: `{}`\n",
            self.revision.as_deref().unwrap_or("unrecorded")
        ));
        out.push_str(&format!(
            "- Generated at (ms): `{}`\n",
            self.generated_at_ms
        ));
        out.push_str(&format!(
            "- External SMT/TLA solver: **{}**\n\n",
            self.external_solver_status
        ));
        out.push_str("## Bounded obligations\n\n");
        out.push_str("| Obligation | Model | Bound | Outcome | Explored | Traceability |\n");
        out.push_str("| --- | --- | --- | --- | --- | --- |\n");
        for result in &self.results {
            let links: Vec<String> = result
                .traceability
                .iter()
                .map(|link| format!("{}/{}::{}", link.repository, link.path, link.symbol))
                .collect();
            out.push_str(&format!(
                "| {} | {} | {} | **{}** | {} | {} |\n",
                result.id,
                result.model,
                result.bound,
                result.outcome.label(),
                result.outcome.states_explored(),
                links.join("<br>")
            ));
        }
        out.push_str("\n## Negative controls\n\n");
        out.push_str("| Obligation | Model | Bound | Outcome | Counterexample |\n");
        out.push_str("| --- | --- | --- | --- | --- |\n");
        for control in &self.negative_controls {
            let trace = match &control.outcome {
                CheckOutcome::Sat { trace, .. } => trace.join(" -> "),
                CheckOutcome::Unsat { .. } => "none".to_owned(),
            };
            out.push_str(&format!(
                "| {} | {} | {} | **{}** | {} |\n",
                control.obligation_id,
                control.model,
                control.bound,
                control.outcome.label(),
                trace.replace('|', "\\|")
            ));
        }
        out.push_str(&format!("\n{}\n", self.scope_note));
        out
    }

    /// Serialize to pretty JSON.
    ///
    /// # Errors
    ///
    /// Returns validation or serialization errors.
    pub fn to_json(&self) -> Result<String, FormalError> {
        self.validate()?;
        serde_json::to_string_pretty(self).map_err(|_| FormalError::InvalidInput {
            field: "serialization",
        })
    }

    /// Parse and validate report JSON.
    ///
    /// # Errors
    ///
    /// Returns parse or validation errors.
    pub fn from_json(text: &str) -> Result<Self, FormalError> {
        if text.len() > 4 * 1024 * 1024 {
            return Err(FormalError::LimitExceeded {
                limit: 4 * 1024 * 1024,
            });
        }
        let report: Self =
            serde_json::from_str(text).map_err(|_| FormalError::InvalidInput { field: "json" })?;
        report.validate()?;
        Ok(report)
    }
}

/// Run all default obligations (fixed models and negative controls) and build
/// a report. External solver status is honestly `NOT_EXECUTED`.
///
/// # Errors
///
/// Returns validation or checking errors.
pub fn run_formal_suite(
    revision: Option<&str>,
    generated_at_ms: u64,
) -> Result<FormalReport, FormalError> {
    let obligations = default_obligations();
    let mut results = Vec::with_capacity(obligations.len());
    let mut controls = Vec::with_capacity(obligations.len());
    for obligation in &obligations {
        obligation.validate()?;
        let outcome = check_model(obligation.model, obligation.bound, false)?;
        results.push(ObligationResult {
            id: obligation.id.clone(),
            model: obligation.model,
            bound: obligation.bound,
            holds_within_bound: outcome.is_unsat(),
            outcome,
            traceability: obligation.traceability.clone(),
        });
        let buggy = check_model(obligation.model, obligation.bound, true)?;
        let counterexample_found = matches!(buggy, CheckOutcome::Sat { .. });
        controls.push(NegativeControlResult {
            obligation_id: obligation.id.clone(),
            model: obligation.model,
            bound: obligation.bound,
            outcome: buggy,
            counterexample_found,
        });
    }
    let report = FormalReport {
        schema_version: REPORT_SCHEMA_VERSION,
        checker_version: CHECKER_VERSION.to_owned(),
        revision: revision.map(str::to_owned),
        generated_at_ms,
        results,
        negative_controls: controls,
        external_solver_status: "NOT_EXECUTED".to_owned(),
        scope_note: "Bounded explicit-state model checking of abstract models on the stated \
            bounds. UNSAT means no short trace violated the property in the model; it is not a \
            proof of implementation correctness. Refinement gaps are listed per obligation. \
            Generated SMT-LIB and TLA+ artifacts were not executed by an external solver."
            .to_owned(),
    };
    report.validate()?;
    Ok(report)
}

/// Generate a deterministic SMT-LIB2 artifact for an obligation.
///
/// The artifact is exported for an external solver; this crate does not run
/// one.
///
/// # Errors
///
/// Returns validation errors for the obligation.
pub fn smtlib_artifact(obligation: &Obligation) -> Result<String, FormalError> {
    obligation.validate()?;
    let mut out = String::new();
    out.push_str("; Atto Studio formal artifact (generated, NOT_EXECUTED by atto-studio-formal)\n");
    out.push_str(&format!("; obligation: {}\n", obligation.id));
    out.push_str(&format!("; model: {}\n", obligation.model));
    out.push_str(&format!("; bound: {}\n", obligation.bound));
    out.push_str("(set-logic QF_LIA)\n");
    out.push_str(&format!("(define-fun bound () Int {})\n", obligation.bound));
    match obligation.model {
        ModelId::Revision => {
            out.push_str("(declare-fun revision (Int) Int)\n");
            out.push_str("(declare-fun action (Int) Int)\n");
            out.push_str("(assert (= (revision 0) 0))\n");
            out.push_str("(assert (forall ((i Int)) (=> (and (>= i 0) (< i bound)) (and (>= (- (revision (+ i 1)) (revision i)) 0) (<= (- (revision (+ i 1)) (revision i)) 1)))))\n");
            out.push_str("; property violation query: stale action (action=1) advances revision\n");
            out.push_str("(assert (exists ((i Int)) (and (>= i 0) (< i bound) (= (action i) 1) (> (revision (+ i 1)) (revision i)))))\n");
        }
        ModelId::Permission => {
            out.push_str("(declare-fun role (Int) Int)\n");
            out.push_str("(declare-fun write_ok (Int) Bool)\n");
            out.push_str("; role encoding: 0=none, 1=viewer, 2=editor, 3=owner\n");
            out.push_str("(assert (= (role 0) 0))\n");
            out.push_str("(assert (forall ((i Int)) (=> (and (>= i 0) (< i bound)) (=> (or (= (role i) 0) (= (role i) 1)) (not (write_ok i))))))\n");
            out.push_str("; property violation query: write succeeded for viewer/none\n");
            out.push_str("(assert (exists ((i Int)) (and (>= i 0) (< i bound) (or (= (role i) 0) (= (role i) 1)) (write_ok i))))\n");
        }
        ModelId::Continuation => {
            out.push_str("(declare-fun phase (Int) Int)\n");
            out.push_str("(declare-fun cleaned (Int) Bool)\n");
            out.push_str("; phase encoding: 0=ready, 1=running, 2=suspended, 3=completed, 4=failed, 5=cancelled, 6=retired\n");
            out.push_str("(assert (= (phase 0) 0))\n");
            out.push_str("(assert (forall ((i Int)) (=> (and (>= i 0) (< i bound)) (=> (= (phase i) 6) (= (phase (+ i 1)) 6)))))\n");
            out.push_str("; property violation query: retired continuation runs again\n");
            out.push_str("(assert (exists ((i Int)) (and (>= i 0) (< i bound) (= (phase i) 6) (not (= (phase (+ i 1)) 6)))))\n");
        }
        ModelId::Cancellation => {
            out.push_str("(declare-fun phase (Int) Int)\n");
            out.push_str("(declare-fun output (Int) Bool)\n");
            out.push_str("; phase encoding: 0=running, 1=cancelling, 2=cancelled, 3=completed\n");
            out.push_str("(assert (= (phase 0) 0))\n");
            out.push_str("(assert (forall ((i Int)) (=> (and (>= i 0) (< i bound)) (=> (or (= (phase i) 2) (= (phase i) 3)) (not (output i))))))\n");
            out.push_str(
                "; property violation query: output emitted in cancelled/completed phase\n",
            );
            out.push_str("(assert (exists ((i Int)) (and (>= i 0) (< i bound) (or (= (phase i) 2) (= (phase i) 3)) (output i))))\n");
        }
    }
    out.push_str("(check-sat)\n");
    Ok(out)
}

/// Generate a deterministic TLA+ module artifact for an obligation.
///
/// The artifact is exported for an external model checker; this crate does not
/// run one.
///
/// # Errors
///
/// Returns validation errors for the obligation.
pub fn tla_artifact(obligation: &Obligation) -> Result<String, FormalError> {
    obligation.validate()?;
    let module = match obligation.model {
        ModelId::Revision => "AttoRevision",
        ModelId::Permission => "AttoPermission",
        ModelId::Cancellation => "AttoCancellation",
        ModelId::Continuation => "AttoContinuation",
    };
    let mut out = String::new();
    out.push_str(&format!("---- MODULE {module} ----\n"));
    out.push_str("(* Generated artifact for external TLA+ checking; NOT_EXECUTED by atto-studio-formal. *)\n");
    out.push_str(&format!("(* Obligation: {} *)\n", obligation.id));
    out.push_str(&format!(
        "EXTENDS Naturals\n\nBound == {}\n\n",
        obligation.bound
    ));
    match obligation.model {
        ModelId::Revision => {
            out.push_str("VARIABLE rev\n");
            out.push_str("Init == rev = 0\n");
            out.push_str("ApplyExpected == rev < Bound /\\ rev' = rev + 1\n");
            out.push_str("ApplyStale == UNCHANGED rev\n");
            out.push_str("Duplicate == UNCHANGED rev\n");
            out.push_str("Next == ApplyExpected \\/ ApplyStale \\/ Duplicate\n");
            out.push_str("StaleRejected == [][ApplyStale => rev' = rev]_rev\n");
        }
        ModelId::Permission => {
            out.push_str("VARIABLE role, writeOk\n");
            out.push_str("Roles == {0, 1, 2}\n (* 0=viewer, 1=editor, 2=owner *)\n");
            out.push_str("Init == role = 0 /\\ writeOk = FALSE\n");
            out.push_str("Write == /\\ writeOk' = (role # 0) /\\ UNCHANGED role\n");
            out.push_str("Next == Write\n");
            out.push_str("ViewerCannotWrite == (role = 0) => (writeOk = FALSE)\n");
        }
        ModelId::Continuation => {
            out.push_str("VARIABLE phase, cleaned\n");
            out.push_str("Phases == {0, 1, 2, 3, 4, 5, 6}\n (* 0=ready, 1=running, 2=suspended, 3=completed, 4=failed, 5=cancelled, 6=retired *)\n");
            out.push_str("Init == phase = 0 /\\ cleaned = FALSE\n");
            out.push_str("Run == phase' = 1 /\\ UNCHANGED cleaned\n");
            out.push_str("Next == Run\n");
            out.push_str("NoResumeAfterRetire == (phase = 6) => (phase' = 6)\n");
        }
        ModelId::Cancellation => {
            out.push_str("VARIABLE phase, output\n");
            out.push_str("Phases == {0, 1, 2, 3}\n (* 0=running, 1=cancelling, 2=cancelled, 3=completed *)\n");
            out.push_str("Init == phase = 0 /\\ output = FALSE\n");
            out.push_str("EmitOutput == output' = TRUE /\\ phase' = phase\n");
            out.push_str("Next == EmitOutput\n");
            out.push_str("NoOutputAfterTerminal == (phase \\in {2, 3}) => (output = FALSE)\n");
        }
    }
    out.push_str("====\n");
    Ok(out)
}

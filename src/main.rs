//! `atto-formal` command line front end for bounded formal assurance.

use std::path::PathBuf;
use std::process::ExitCode;

use atto_studio_formal::{
    default_obligations, run_formal_suite, smtlib_artifact, tla_artifact, CHECKER_VERSION,
};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(output) => {
            println!("{output}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::from(1)
        }
    }
}

fn flag_value<'a>(args: &'a [String], flag: &str) -> Result<Option<&'a str>, String> {
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == flag {
            return iter
                .next()
                .map(|value| Some(value.as_str()))
                .ok_or_else(|| format!("missing value for {flag}"));
        }
    }
    Ok(None)
}

fn run(args: &[String]) -> Result<String, String> {
    match args.first().map(String::as_str).unwrap_or("") {
        "version" => Ok(CHECKER_VERSION.to_owned()),
        "run" => {
            let revision = flag_value(args, "--revision")?;
            let report = run_formal_suite(revision, 0).map_err(|error| error.to_string())?;
            match flag_value(args, "--format")?.unwrap_or("json") {
                "json" => report.to_json().map_err(|error| error.to_string()),
                "markdown" => Ok(report.to_markdown()),
                other => Err(format!("unsupported format {other}")),
            }
        }
        "artifacts" => {
            let dir = PathBuf::from(flag_value(args, "--out")?.ok_or("missing --out <dir>")?);
            std::fs::create_dir_all(&dir)
                .map_err(|_| "cannot create output directory".to_owned())?;
            let mut written = Vec::new();
            for obligation in default_obligations() {
                let smt = smtlib_artifact(&obligation).map_err(|error| error.to_string())?;
                let tla = tla_artifact(&obligation).map_err(|error| error.to_string())?;
                let smt_path = dir.join(format!("{}.smt2", obligation.id));
                let tla_path = dir.join(format!("{}.tla", obligation.id));
                std::fs::write(&smt_path, smt)
                    .map_err(|_| "cannot write SMT artifact".to_owned())?;
                std::fs::write(&tla_path, tla)
                    .map_err(|_| "cannot write TLA artifact".to_owned())?;
                written.push(smt_path.display().to_string());
                written.push(tla_path.display().to_string());
            }
            Ok(written.join("\n"))
        }
        _ => Err("usage: atto-formal <version|run|artifacts> [options]".to_owned()),
    }
}

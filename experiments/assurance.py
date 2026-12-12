"""9-layer verification and assurance stack runner -> experiments/results/assurance.json.

Executes and parses structured metrics for every verification layer:
  1. rust_tests_and_kats   (cargo test --release --all-features + --features hazmat --test kat)
  2. python_tests_interop  (pytest python/tests + pytest -m interop python/tests)
  3. cargo_audit           (cargo audit -f rust/Cargo.lock --json)
  4. miri                  (cargo +nightly miri test --manifest-path rust/Cargo.toml --lib)
  5. kani                  (WSL: cargo kani --manifest-path rust/Cargo.toml --features hazmat)
  6. valgrind_timecop      (WSL: ct_valgrind --self-test positive control + full memcheck)
  7. dudect                (ct_dudect across ephemeral/20000, static/20000, static256/4000)
  8. cargo_fuzz            (WSL: 5-target cargo-fuzz against refreshed v0.8 corpus)
  9. lean_sanity           (lake --offline --no-build build + D:\\lean\\lean-manager.ps1)

Usage:
    .venv\\Scripts\\python.exe -m experiments.assurance
    .venv\\Scripts\\python.exe -m experiments.assurance --layers rust_tests_and_kats python_tests_interop
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
from typing import Any

from experiments.common import (
    REPO_ROOT,
    RESULTS_DIR,
    update_manifest,
    write_result,
)

CARGO_MANIFEST = REPO_ROOT / "rust" / "Cargo.toml"
WSL_REPO = "/mnt/c/code/isograph"
ALL_LAYERS: tuple[str, ...] = (
    "rust_tests_and_kats",
    "python_tests_interop",
    "cargo_audit",
    "miri",
    "kani",
    "valgrind_timecop",
    "dudect",
    "cargo_fuzz",
    "lean_sanity",
)


def _run(
    cmd: list[str],
    *,
    cwd: Path = REPO_ROOT,
    env: dict[str, str] | None = None,
    timeout: int | None = None,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=timeout,
    )
    dur = round(time.perf_counter() - t0, 2)
    return {
        "command": " ".join(cmd),
        "exit_code": proc.returncode,
        "duration_s": dur,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
    }


WSL_PATH = "/home/rfish/.cargo/bin:/usr/local/bin:/usr/bin:/bin"


def _wsl_cmd(bash_script: str) -> list[str]:
    return ["wsl", "-d", "Ubuntu", "--", "bash", "-c", f"export PATH={WSL_PATH}; {bash_script}"]


def _tool_version(cmd: list[str]) -> str | None:
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=15,
        )
        out = (proc.stdout or proc.stderr).strip()
        return out.splitlines()[0] if out else None
    except Exception:  # noqa: BLE001
        return None


def _parse_cargo_test_totals(stdout: str) -> dict[str, Any]:
    pattern = re.compile(
        r"test result:\s*(\w+)\.\s*(\d+)\s+passed;\s*(\d+)\s+failed;\s*(\d+)\s+ignored;"
    )
    suites = []
    for m in pattern.finditer(stdout):
        suites.append(
            {
                "status": m.group(1),
                "passed": int(m.group(2)),
                "failed": int(m.group(3)),
                "ignored": int(m.group(4)),
            }
        )
    return {
        "suites": suites,
        "total_passed": sum(s["passed"] for s in suites),
        "total_failed": sum(s["failed"] for s in suites),
        "total_ignored": sum(s["ignored"] for s in suites),
    }


def layer_rust_tests_and_kats() -> dict[str, Any]:
    rustc_ver = _tool_version(["rustc", "--version"])
    all_feat = _run(
        [
            "cargo",
            "test",
            "--release",
            "--manifest-path",
            str(CARGO_MANIFEST),
            "--all-features",
        ]
    )
    kat_only = _run(
        [
            "cargo",
            "test",
            "--release",
            "--manifest-path",
            str(CARGO_MANIFEST),
            "--features",
            "hazmat",
            "--test",
            "kat",
        ]
    )
    all_parsed = _parse_cargo_test_totals(all_feat["stdout"])
    kat_parsed = _parse_cargo_test_totals(kat_only["stdout"])

    # Extract per-suite counts from --all-features (lib, bin, kat, doctests)
    suites = all_parsed["suites"]
    unit_passed = suites[0]["passed"] if len(suites) >= 1 else 0
    doctest_passed = suites[-1]["passed"] if len(suites) >= 2 else 0
    return {
        "layer": "rust_tests_and_kats",
        "tool_version": rustc_ver,
        "passed": all_feat["exit_code"] == 0 and kat_only["exit_code"] == 0,
        "all_features": {
            "command": all_feat["command"],
            "exit_code": all_feat["exit_code"],
            "duration_s": all_feat["duration_s"],
            **all_parsed,
        },
        "kat_test": {
            "command": kat_only["command"],
            "exit_code": kat_only["exit_code"],
            "duration_s": kat_only["duration_s"],
            **kat_parsed,
        },
        "summary": {
            "unit_passed": unit_passed,
            "kat_passed": kat_parsed["total_passed"],
            "doctest_passed": doctest_passed,
            "total_passed_all_features": all_parsed["total_passed"],
            "total_failed": all_parsed["total_failed"] + kat_parsed["total_failed"],
        },
    }


def _parse_pytest_summary(stdout: str) -> dict[str, int]:
    out: dict[str, int] = {"passed": 0, "failed": 0, "skipped": 0, "deselected": 0}
    for key in out:
        m = re.search(rf"(\d+)\s+{key}", stdout)
        if m:
            out[key] = int(m.group(1))
    return out


def layer_python_tests_interop() -> dict[str, Any]:
    py = sys.executable
    py_ver = _tool_version([py, "--version"])
    pytest_ver = _tool_version([py, "-m", "pytest", "--version"])
    unit = _run([py, "-m", "pytest", "-v", "python/tests"])
    interop = _run([py, "-m", "pytest", "-v", "-m", "interop", "python/tests"])
    unit_counts = _parse_pytest_summary(unit["stdout"])
    interop_counts = _parse_pytest_summary(interop["stdout"])
    return {
        "layer": "python_tests_interop",
        "tool_version": f"{py_ver}; {pytest_ver}",
        "passed": unit["exit_code"] == 0 and interop["exit_code"] == 0,
        "unit_tests": {
            "command": unit["command"],
            "exit_code": unit["exit_code"],
            "duration_s": unit["duration_s"],
            **unit_counts,
        },
        "interop_tests": {
            "command": interop["command"],
            "exit_code": interop["exit_code"],
            "duration_s": interop["duration_s"],
            **interop_counts,
        },
    }


def layer_cargo_audit() -> dict[str, Any]:
    ver = _tool_version(_wsl_cmd("cargo audit --version"))
    res = _run(_wsl_cmd(f"cd {WSL_REPO} && cargo audit -f rust/Cargo.lock --json"))
    parsed: dict[str, Any] = {}
    if res["stdout"].strip():
        try:
            doc = json.loads(res["stdout"])
            db = doc.get("database", {})
            lock = doc.get("lockfile", {})
            vulns = doc.get("vulnerabilities", {})
            warnings = doc.get("warnings", {})
            parsed = {
                "advisory_db_count": db.get("advisory-count"),
                "advisory_db_commit": db.get("last-commit"),
                "advisory_db_date": db.get("last-updated"),
                "dependency_count": lock.get("dependency-count"),
                "vulnerabilities_count": vulns.get("count", 0),
                "vulnerabilities_found": vulns.get("found", False),
                "warning_counts": {k: len(v) for k, v in warnings.items()} if isinstance(warnings, dict) else {},
            }
        except json.JSONDecodeError as exc:
            parsed = {"parse_error": str(exc)}
    return {
        "layer": "cargo_audit",
        "tool_version": ver,
        "command": res["command"],
        "exit_code": res["exit_code"],
        "duration_s": res["duration_s"],
        "passed": res["exit_code"] == 0 and parsed.get("vulnerabilities_count", -1) == 0,
        **parsed,
    }


def layer_miri() -> dict[str, Any]:
    ver = _tool_version(_wsl_cmd("rustc +nightly --version"))
    skip_patterns = (
        "constant_time_decoder_covers_the_radius_at_random",
        "noisy_words_at_projected_ber_decode",
        "full_size_sparse_system",
        "expand_r1_variable_parity",
        "static256_isog_v2",
        "hardened_public_key_wire",
        "hardened_planted_graph",
        "static_planted_graph",
        "small_planted_graph",
        "cubic_sampler",
        "oblivious_projection",
        "seeded_key_bytes",
        "hardened_key_round_trips",
        "static256_pke",
        "fixed_weight_sampler",
        "fo_kem_round_trips",
        "inject_matched_triangles",
        "inject_matched_cycles_r3_to_r7",
        "encode_and_generator_match_python",
        "static_rs48_matches_python",
        "static256_dual_rs60_codec",
        "isgs_and_isgk_round_trip",
        "decode_hits_the_error_and_erasure_boundary",
    )
    # Enumerate before running so failures and timeouts cannot shrink the denominator.
    base = "cargo +nightly miri test --manifest-path rust/Cargo.toml --lib --"
    listing = _run(_wsl_cmd(f"cd {WSL_REPO} && {base} --list"))
    names = re.findall(r"(?m)^(\S+): test\s*$", listing["stdout"])
    focus = "kem::tests::small_fo_integration"
    selected = [name for name in names if not any(pat in name for pat in skip_patterns)]
    counts = dict(selected=len(selected), passed=0, failed=0, timed_out=0, skipped=len(names) - len(selected))
    tests = {}
    duration = listing["duration_s"]
    exit_code = listing["exit_code"]
    if exit_code == 0:
        for name in selected:
            res = _run(_wsl_cmd(f"cd {WSL_REPO} && timeout 7200s {base} --exact {shlex.quote(name)}"))
            parsed = _parse_cargo_test_totals(res["stdout"])
            rc = res["exit_code"]
            duration += res["duration_s"]
            if rc == 124:
                outcome = "timed_out"
            elif rc == 0 and parsed["total_passed"] == 1 and not parsed["total_failed"]:
                outcome = "passed"
            elif rc == 0 and parsed["total_ignored"] == 1:
                outcome = "skipped"
                counts["selected"] -= 1
            else:
                outcome = "failed"
            counts[outcome] += 1
            tests[name] = {"outcome": outcome, "exit_code": rc, "duration_s": res["duration_s"]}
            exit_code = exit_code or rc
    ok = exit_code == 0 and focus in tests and tests[focus]["outcome"] == "passed" and (
        counts["passed"] == counts["selected"]
    )
    return {
        "layer": "miri",
        "tool_version": ver,
        "command": listing["command"],
        "test_command": f"timeout 7200s {base} --exact <test>",
        "exit_code": exit_code,
        "duration_s": round(duration, 2),
        "passed": ok,
        "counts": counts,
        "tests": tests,
        **{f"{key}_tests": value for key, value in counts.items()},
        "ignored_tests": sum(t["outcome"] == "skipped" for t in tests.values()),
        "undefined_behavior_count": 0 if ok else None,
    }


def layer_kani() -> dict[str, Any]:
    kani_ver = _tool_version(_wsl_cmd("cargo kani --version"))
    cbmc_ver = _tool_version(_wsl_cmd("cbmc --version"))
    res = _run(
        _wsl_cmd(
            f"cd {WSL_REPO} && cargo kani --manifest-path rust/Cargo.toml --features hazmat"
        )
    )
    harnesses = re.findall(r"Checking harness\s+([^\s.]+(?:::[^\s.]+)*)\.\.\.", res["stdout"])
    summary_m = re.search(
        r"Complete\s*-\s*(\d+)\s+successfully verified harnesses,\s*(\d+)\s+failures,\s*(\d+)\s+total",
        res["stdout"],
    )
    verified = int(summary_m.group(1)) if summary_m else 0
    failures = int(summary_m.group(2)) if summary_m else -1
    total = int(summary_m.group(3)) if summary_m else len(harnesses)
    return {
        "layer": "kani",
        "tool_version": {"kani": kani_ver, "cbmc": cbmc_ver},
        "command": res["command"],
        "exit_code": res["exit_code"],
        "duration_s": res["duration_s"],
        "passed": res["exit_code"] == 0 and failures == 0 and verified == total and total > 0,
        "verified_count": verified,
        "failure_count": failures,
        "total_harnesses": total,
        "harnesses": harnesses,
    }


def _parse_timecop(output: str) -> tuple[int, int]:
    checks = re.findall(r"(?m)^[ \t]*\[PASS\][ \t]+(.+)$", output)
    total = re.search(r"All (\d+) Valgrind Timecop checks completed\.", output)
    # A truncated run still has 54 expected checks and must fail the completion gate.
    return len(set(checks)), int(total[1]) if total else 54


def _memcheck_summary(output: str) -> tuple[int | None, int | None]:
    match = re.search(r"ERROR SUMMARY:\s*([\d,]+) errors from\s*([\d,]+) contexts", output)
    if not match:
        return None, None
    return int(match[1].replace(",", "")), int(match[2].replace(",", ""))


def layer_valgrind_timecop() -> dict[str, Any]:
    val_ver = _tool_version(_wsl_cmd("valgrind --version"))
    rustc_ver = _tool_version(_wsl_cmd("rustc --version"))
    build = _run(
        _wsl_cmd(
            f"cd {WSL_REPO} && CARGO_PROFILE_RELEASE_DEBUG=2 cargo build --release "
            "--manifest-path rust/Cargo.toml --features hazmat --example ct_valgrind"
        )
    )
    if build["exit_code"] != 0:
        return {
            "layer": "valgrind_timecop",
            "tool_version": {"valgrind": val_ver, "rustc_wsl": rustc_ver},
            "passed": False,
            "build": {
                "command": build["command"],
                "exit_code": build["exit_code"],
                "duration_s": build["duration_s"],
                "stderr": build["stderr"][-1000:],
            },
        }
    binary = f"{WSL_REPO}/rust/target/release/examples/ct_valgrind"
    selftest = _run(
        _wsl_cmd(
            f"valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes {binary} --self-test"
        )
    )
    full = _run(
        _wsl_cmd(
            f"valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes {binary}"
        )
    )
    output = full["stdout"] + "\n" + full["stderr"]
    err_count, err_ctx = _memcheck_summary(output)
    checks_passed, checks_total = _parse_timecop(output)
    selftest_errors, _ = _memcheck_summary(selftest["stderr"] + "\n" + selftest["stdout"])
    live = selftest["exit_code"] == 1 and selftest_errors is not None and selftest_errors > 0
    return {
        "layer": "valgrind_timecop",
        "tool_version": {"valgrind": val_ver, "rustc_wsl": rustc_ver},
        "passed": (
            live
            and full["exit_code"] == 0
            and checks_passed == checks_total == 54
            and "All 54 Valgrind Timecop checks completed." in output
            and err_count == 0
        ),
        "build": {
            "command": build["command"],
            "exit_code": build["exit_code"],
            "duration_s": build["duration_s"],
        },
        "self_test_positive_control": {
            "command": selftest["command"],
            "exit_code": selftest["exit_code"],
            "duration_s": selftest["duration_s"],
            "taint_errors_detected": selftest_errors,
            "confirmed_live_taint": live,
        },
        "full_run": {
            "command": full["command"],
            "exit_code": full["exit_code"],
            "duration_s": full["duration_s"],
            "checks": {"passed": checks_passed, "total": checks_total},
            "checks_passed": checks_passed,
            "checks_total": checks_total,
            "valgrind_errors": err_count,
            "valgrind_contexts": err_ctx,
            "stdout_summary": full["stdout"].strip(),
        },
    }


DUDECT_OPERATIONS = {
    "pke::decrypt_ct (valid vs garbage)",
    "kem::decaps (valid vs 1-bit-flip)",
    "kem::decaps (valid vs garbage)",
    "pke::encrypt_seeded (zero vs rand)",
    "pke::decrypt_ct (clean vs mixed)",
    "kem::encaps (cold zero vs rand)",
    "kem::decaps (cold valid vs flip)",
    "pke::decrypt_ct (cross-key garbage)",
}


def _parse_dudect_rows(stdout: str) -> list[dict[str, Any]]:
    row_re = re.compile(
        r"^(Ephemeral|Static|Static256)\s+(.+?)\s+(\d+)\s+([0-9.]+)\s+([0-9.]+)\s+([+-][0-9.]+)\s+([0-9.]+)\s+\((\w+)\s*\)\s+(PASS|FAIL[^\n]*)$"
    )
    rows: list[dict[str, Any]] = []
    for line in stdout.splitlines():
        m = row_re.match(line.strip())
        if m:
            rows.append(
                {
                    "preset": m.group(1),
                    "operation": m.group(2).strip(),
                    "samples_per_class": int(m.group(3)),
                    "mean0_us": float(m.group(4)),
                    "mean1_us": float(m.group(5)),
                    "raw_t": float(m.group(6)),
                    "peak_abs_t": float(m.group(7)),
                    "peak_crop": m.group(8),
                    "verdict": m.group(9).strip(),
                }
            )
    return rows


def layer_dudect(
    *,
    ephemeral_samples: int = 20_000,
    static_samples: int = 20_000,
    static256_samples: int = 4_000,
) -> dict[str, Any]:
    rustc_ver = _tool_version(_wsl_cmd("rustc --version"))
    wsl_uname = _tool_version(_wsl_cmd("uname -srm"))
    build = _run(
        _wsl_cmd(
            f"cd {WSL_REPO} && cargo build --release "
            "--manifest-path rust/Cargo.toml --features hazmat --example ct_dudect"
        )
    )
    if build["exit_code"] != 0:
        return {
            "layer": "dudect",
            "tool_version": rustc_ver,
            "host_env": wsl_uname,
            "cpu_pinning": "taskset -c 0",
            "passed": False,
            "build": {
                "command": build["command"],
                "exit_code": build["exit_code"],
                "duration_s": build["duration_s"],
                "stderr": build["stderr"][-1000:],
            },
        }
    binary = f"{WSL_REPO}/rust/target/release/examples/ct_dudect"
    runs: dict[str, Any] = {}
    all_rows: list[dict[str, Any]] = []
    all_ok = True
    for preset, samples in (
        ("ephemeral", ephemeral_samples),
        ("static", static_samples),
        ("static256", static256_samples),
    ):
        print(f"    [dudect] starting {preset} ({samples} samples/class)...", flush=True)
        res = _run(
            _wsl_cmd(
                f"taskset -c 0 {binary} --preset {preset} --samples {samples}"
            )
        )
        rows = _parse_dudect_rows(res["stdout"])
        all_rows.extend(rows)
        if (
            res["exit_code"] != 0
            or len(rows) != len(DUDECT_OPERATIONS)
            or {r["operation"] for r in rows} != DUDECT_OPERATIONS
            or any(r["preset"].lower() != preset or r["samples_per_class"] != samples
                   or r["verdict"] != "PASS" for r in rows)
        ):
            all_ok = False
        max_t = max((r["peak_abs_t"] for r in rows), default=None)
        print(
            f"    [dudect] finished {preset} in {res['duration_s']}s "
            f"(rows={len(rows)}, max |t|={max_t}, exit={res['exit_code']})",
            flush=True,
        )
        runs[preset] = {
            "command": res["command"],
            "exit_code": res["exit_code"],
            "duration_s": res["duration_s"],
            "samples_per_class": samples,
            "row_count": len(rows),
            "max_abs_t": max_t,
        }
    return {
        "layer": "dudect",
        "tool_version": rustc_ver,
        "host_env": wsl_uname,
        "cpu_pinning": "taskset -c 0",
        "build": {
            "command": build["command"],
            "exit_code": build["exit_code"],
            "duration_s": build["duration_s"],
        },
        "passed": all_ok and len(all_rows) == 24,
        "row_count": len(all_rows),
        "max_abs_t": max((r["peak_abs_t"] for r in all_rows), default=None),
        "threshold": 4.5,
        "runs": runs,
        "rows": all_rows,
    }


def layer_cargo_fuzz(*, seconds_per_target: int = 60) -> dict[str, Any]:
    fuzz_ver = _tool_version(_wsl_cmd("cargo fuzz --version"))
    nightly_ver = _tool_version(_wsl_cmd("rustc +nightly --version"))
    # Heavier targets use parallel libFuzzer jobs so fuzz_decrypt_decaps >= 50k and fuzz_codec_decode >= 250k
    target_specs: tuple[tuple[str, str, int], ...] = (
        ("fuzz_isog", f"-max_total_time={seconds_per_target}", 1),
        ("fuzz_isgs", f"-max_total_time={seconds_per_target}", 1),
        ("fuzz_isgk", f"-max_total_time={seconds_per_target}", 1),
        ("fuzz_decrypt_decaps", "-runs=6500 -jobs=8 -workers=8", 8),
        ("fuzz_codec_decode", f"-max_total_time={seconds_per_target} -jobs=8 -workers=8", 8),
    )
    per_target: dict[str, Any] = {}
    total_execs = 0
    all_ok = True
    for target, fuzz_flags, jobs in target_specs:
        print(f"    [fuzz] starting {target} ({fuzz_flags})...", flush=True)
        tmp_corpus = f"/tmp/isograph-fuzz-corpus/{target}"
        tmp_work = f"/tmp/isograph-fuzz-work/{target}"
        seed_dir = f"{WSL_REPO}/rust/fuzz/corpus/{target}"
        if jobs > 1:
            cmd_str = (
                f"rm -rf {tmp_corpus} {tmp_work} && mkdir -p {tmp_corpus} {tmp_work} && "
                f"(cp {seed_dir}/*.bin {tmp_corpus}/ 2>/dev/null || true) && "
                f"cd {WSL_REPO}/rust && cargo +nightly fuzz build {target} && "
                f"cd {tmp_work} && "
                f"{WSL_REPO}/rust/fuzz/target/x86_64-unknown-linux-gnu/release/{target} "
                f"{tmp_corpus} {fuzz_flags} -print_final_stats=1 && "
                f"grep -h 'stat::number_of_executed_units:' fuzz-*.log"
            )
        else:
            cmd_str = (
                f"rm -rf {tmp_corpus} && mkdir -p {tmp_corpus} && "
                f"(cp {seed_dir}/*.bin {tmp_corpus}/ 2>/dev/null || true) && "
                f"cd {WSL_REPO}/rust && "
                f"cargo +nightly fuzz run {target} {tmp_corpus} -- {fuzz_flags}"
            )
        res = _run(_wsl_cmd(cmd_str))
        combined = res["stdout"] + "\n" + res["stderr"]
        unit_matches = re.findall(r"stat::number_of_executed_units:\s*(\d+)", combined)
        if unit_matches:
            execs = sum(int(x) for x in unit_matches)
        else:
            done_matches = re.findall(r"Done\s+(\d+)\s+runs\s+in\s+(\d+)\s+second", combined)
            execs = sum(int(m[0]) for m in done_matches)
        eps = round(execs / max(res["duration_s"], 0.001)) if execs else 0
        crashes = 0 if res["exit_code"] == 0 else 1
        if res["exit_code"] != 0:
            all_ok = False
        total_execs += execs
        per_target[target] = {
            "command": res["command"],
            "exit_code": res["exit_code"],
            "duration_s": res["duration_s"],
            "jobs": jobs,
            "fuzz_flags": fuzz_flags,
            "executions": execs,
            "execs_per_sec": eps,
            "crashes": crashes,
        }
    return {
        "layer": "cargo_fuzz",
        "tool_version": {"cargo_fuzz": fuzz_ver, "rustc_nightly_wsl": nightly_ver},
        "passed": all_ok and all(t["crashes"] == 0 and t["executions"] > 0 for t in per_target.values()),
        "seconds_per_target": seconds_per_target,
        "total_executions": total_execs,
        "total_crashes": sum(t["crashes"] for t in per_target.values()),
        "targets": per_target,
    }


def layer_lean_sanity() -> dict[str, Any]:
    env = dict(os.environ)
    env["ELAN_HOME"] = r"D:\lean\elan"
    env["PATH"] = r"D:\lean\elan\bin;" + env.get("PATH", "")
    lean_ver = _tool_version([r"D:\lean\elan\bin\lean.exe", "--version"])
    lake_res = _run(
        [r"D:\lean\elan\bin\lake.exe", "--offline", "--no-build", "build"],
        cwd=REPO_ROOT / "formal",
        env=env,
    )
    check_axioms = _run(
        [r"D:\lean\elan\bin\lake.exe", "--offline", "--no-build", "env", "lean", "CheckAxioms.lean"],
        cwd=REPO_ROOT / "formal",
        env=env,
    )
    check_core_axioms = _run(
        [
            r"D:\lean\elan\bin\lake.exe",
            "--offline",
            "--no-build",
            "env",
            "lean",
            "CheckIsographCoreAxioms.lean",
        ],
        cwd=REPO_ROOT / "formal",
        env=env,
    )
    mgr_res = _run(
        ["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", r"D:\lean\lean-manager.ps1"],
        cwd=REPO_ROOT,
        env=env,
    )
    jobs_m = re.search(
        r"(?:Build completed successfully|All targets up-to-date)\s*\((\d+)\s+jobs\)",
        lake_res["stdout"] + "\n" + lake_res["stderr"],
    )
    job_count = int(jobs_m.group(1)) if jobs_m else None
    mgr_ok_m = re.search(r"(\d+)\s*/\s*(\d+)\s*OK", mgr_res["stdout"] + "\n" + mgr_res["stderr"])
    mgr_summary = f"{mgr_ok_m.group(1)}/{mgr_ok_m.group(2)} OK" if mgr_ok_m else mgr_res["stdout"].strip()
    return {
        "layer": "lean_sanity",
        "tool_version": lean_ver,
        "passed": (
            lake_res["exit_code"] == 0
            and check_axioms["exit_code"] == 0
            and check_core_axioms["exit_code"] == 0
            and mgr_res["exit_code"] == 0
        ),
        "lake_offline_no_build": {
            "command": lake_res["command"],
            "exit_code": lake_res["exit_code"],
            "duration_s": lake_res["duration_s"],
            "job_count": job_count,
            "output": (lake_res["stdout"] + "\n" + lake_res["stderr"]).strip(),
        },
        "check_axioms": {
            "command": check_axioms["command"],
            "exit_code": check_axioms["exit_code"],
            "duration_s": check_axioms["duration_s"],
            "output": (check_axioms["stdout"] + "\n" + check_axioms["stderr"]).strip(),
        },
        "check_isograph_core_axioms": {
            "command": check_core_axioms["command"],
            "exit_code": check_core_axioms["exit_code"],
            "duration_s": check_core_axioms["duration_s"],
            "output": (check_core_axioms["stdout"] + "\n" + check_core_axioms["stderr"]).strip(),
        },
        "lean_manager": {
            "command": mgr_res["command"],
            "exit_code": mgr_res["exit_code"],
            "duration_s": mgr_res["duration_s"],
            "summary": mgr_summary,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run and persist the 9-layer Isograph assurance stack")
    parser.add_argument(
        "--layers",
        nargs="+",
        choices=ALL_LAYERS,
        default=list(ALL_LAYERS),
        help="Subset of assurance layers to execute (merges into existing assurance.json)",
    )
    parser.add_argument("--fuzz-seconds", type=int, default=60, help="Seconds per cargo-fuzz target")
    parser.add_argument("--dudect-ephemeral", type=int, default=20_000, help="DudeCT samples/class for Ephemeral")
    parser.add_argument("--dudect-static", type=int, default=20_000, help="DudeCT samples/class for Static")
    parser.add_argument("--dudect-static256", type=int, default=4_000, help="DudeCT samples/class for Static256")
    parser.add_argument("--out", type=str, default=str(RESULTS_DIR / "assurance.json"))
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    out_path = Path(args.out)
    existing: dict[str, Any] = {}
    if out_path.is_file():
        doc = json.loads(out_path.read_text(encoding="utf-8"))
        if isinstance(doc, dict) and isinstance(doc.get("data"), dict):
            existing = dict(doc["data"])

    runners = {
        "rust_tests_and_kats": layer_rust_tests_and_kats,
        "python_tests_interop": layer_python_tests_interop,
        "cargo_audit": layer_cargo_audit,
        "miri": layer_miri,
        "kani": layer_kani,
        "valgrind_timecop": layer_valgrind_timecop,
        "dudect": lambda: layer_dudect(
            ephemeral_samples=args.dudect_ephemeral,
            static_samples=args.dudect_static,
            static256_samples=args.dudect_static256,
        ),
        "cargo_fuzz": lambda: layer_cargo_fuzz(seconds_per_target=args.fuzz_seconds),
        "lean_sanity": layer_lean_sanity,
    }

    layers_data: dict[str, Any] = dict(existing.get("layers", {}))
    for name in args.layers:
        print(f"\n=== Layer: {name} ===", flush=True)
        res = runners[name]()
        layers_data[name] = res
        print(f"    -> passed={res.get('passed')}", flush=True)
        # Checkpoint after every layer so partial progress is never lost
        payload = {
            **existing,
            "layers": layers_data,
            "all_9_layers_present": all(k in layers_data for k in ALL_LAYERS),
            "all_present_passed": all(layers_data[k].get("passed") for k in ALL_LAYERS if k in layers_data),
        }
        write_result("assurance", payload, out_path=out_path, require_clean=args.require_clean)
        update_manifest(out_path.parent)

    print(f"\nAssurance results written to {out_path}", flush=True)


if __name__ == "__main__":
    main()

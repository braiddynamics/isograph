"""Lightweight structured JSONL experiment telemetry logger."""

from datetime import datetime, timezone
import json
from pathlib import Path
import uuid


def default_log_path() -> Path:
    """Use the checkout's ignored logs directory for source and editable installs."""
    source_project = Path(__file__).resolve().parents[2]
    if source_project.name == "python" and (source_project / "pyproject.toml").is_file():
        return source_project.parent / "logs" / "experiments.jsonl"
    return Path("logs") / "experiments.jsonl"


def create_run_id() -> str:
    """Generate a unique UTC-prefixed run identifier."""
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    suffix = uuid.uuid4().hex[:6]
    return f"{stamp}_{suffix}"


def log_experiment(
    record: dict,
    log_path: str | Path | None = None,
) -> None:
    """Append a single JSONL experiment record, ensuring parent dir and timestamp."""
    path = default_log_path() if log_path is None else Path(log_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = dict(record)
    if "timestamp" not in payload:
        payload["timestamp"] = datetime.now(timezone.utc).isoformat()
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(payload) + "\n")

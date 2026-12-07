"""Require a real score bound to the staged dispatch before artifact upload."""
from pathlib import Path
import argparse
import re

from common import MAX_SCORE, latency_floor_ns, read_object
from evaluation_mode import MODES, paths

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / "profiles/dev/profile.json"


def check(score: dict, provenance: dict, evaluation: dict, floor: int, *,
          mode: str = "dev", require_secret_seeds: bool = False) -> None:
    if type(score.get("score")) is not int or not 0 <= score["score"] <= MAX_SCORE:
        raise ValueError("missing or invalid score")
    if type(floor) is not int or score["score"] < floor:
        raise ValueError("score is below the profile's one-hop latency floor")
    metrics = score.get("metrics", {})
    if (metrics.get("mode") != mode or metrics.get("profile_id") != "consensus-fast-dev-v5"
            or metrics.get("verified") is not True or metrics.get("profile_compliant") is not True):
        raise ValueError("score does not certify verification and compliance")
    if (evaluation.get("status") != "completed" or evaluation.get("mode") != mode
            or evaluation.get("score") != score["score"]):
        raise ValueError("score differs from completed evaluation")
    if provenance.get("mode") != mode:
        raise ValueError("dispatch provenance mode differs from requested evaluation mode")
    if metrics.get("submission_sha256") != provenance.get("submission_sha256"):
        raise ValueError("score differs from staged dispatch submission")
    for key in ("submission_sha256", "contract_sha256", "profile_sha256", "artifact_sha256"):
        if not isinstance(metrics.get(key), str) or metrics[key] != evaluation.get(key):
            raise ValueError("score provenance differs from evaluation")
    if require_secret_seeds:
        commitment = metrics.get("seed_commitment")
        if (metrics.get("seeds") != "secret"
                or not isinstance(commitment, str)
                or not re.fullmatch(r"[0-9a-f]{64}", commitment)
                or evaluation.get("seeds") != "secret"
                or evaluation.get("seed_commitment") != commitment):
            raise ValueError("hosted score requires keyed seeds and matching commitment")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--score", type=Path, default=Path("scripts/score.json"))
    parser.add_argument("--provenance", type=Path, default=Path("results/dispatch.json"))
    parser.add_argument("--evaluation", type=Path, default=Path("results/evaluation.json"))
    parser.add_argument("--mode", choices=MODES, default="dev")
    parser.add_argument("--require-secret-seeds", action="store_true")
    args = parser.parse_args()
    profile, _, _ = paths(ROOT, args.mode)
    floor, _ = latency_floor_ns(profile)
    check(read_object(args.score), read_object(args.provenance), read_object(args.evaluation), floor,
          mode=args.mode, require_secret_seeds=args.require_secret_seeds)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

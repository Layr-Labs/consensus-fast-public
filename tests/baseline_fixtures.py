"""Synthetic baseline receipts for plumbing tests; no fixture is a measured proof."""
import common


def source_metadata(root, *, scope="mvp", status="ready"):
    return {"schema_version": 2, "status": status, "scope": scope,
            "source": {"kind": "bundled", "path": "baseline/submission",
                       "sha256": common.digest_paths(root / "baseline/submission")}}


def measured_metadata(root):
    metadata = source_metadata(root)
    metadata.update(contract_sha256=common.contract_digest(root),
                    profile_id="consensus-fast-dev-v5",
                    profile_sha256=common.digest_paths(root / "profiles/dev"),
                    seeds="public", score=123)
    metadata["evidence"] = {"verification": "verified", "profile_compliant": True,
                            "evaluation_mode": "official", "scenarios": 4, "executions": 84,
                            "artifact_sha256": "f" * 64,
                            "submission_sha256": metadata["source"]["sha256"],
                            **{k: metadata[k] for k in ("contract_sha256", "profile_sha256", "seeds")}}
    return metadata

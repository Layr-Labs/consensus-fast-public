"""Select the frozen MVP profile and its release metadata."""
from pathlib import Path

from common import digest_paths, profile_ready, read_object, validate_schema

MODES = ("official", "dev")
DEV_COMPONENTS = ("contract", "verifier", "simulator", "adapter")
OFFICIAL_COMPONENTS = ("contract", "baseline", "verifier", "simulator", "adapter")
MVP_PROFILE = Path("profiles/dev/profile.json")


def official_profile(root: Path) -> Path:
    alias = read_object(root / "profiles/default.json")
    validate_schema(alias, "official profile alias")
    if (alias.get("status") != "alias" or alias.get("profile") != "dev/profile.json"
            or alias.get("profile_sha256") != digest_paths((root / MVP_PROFILE).parent)):
        raise ValueError("official profile alias does not select the frozen MVP profile")
    return root / "profiles" / alias["profile"]


def paths(root: Path, mode: str) -> tuple[Path, Path, Path]:
    if mode == "official":
        return official_profile(root), root / "integration.json", root / "BASELINE.json"
    if mode == "dev":
        return root / MVP_PROFILE, root / "integration.dev.json", root / "BASELINE.json"
    raise ValueError(f"unknown evaluation mode: {mode}")


def pipeline_ready(root: Path, mode: str) -> bool:
    """Validate release wiring; proof and simulation are still required per candidate."""
    profile_path, config_path, _ = paths(root, mode)
    config = read_object(config_path)
    validate_schema(config, f"{mode} integration")
    expected_scope = "mvp" if mode == "official" else "dev"
    if config.get("scope") != expected_scope:
        raise ValueError(f"{mode} integration must explicitly declare {expected_scope} scope")
    if config.get("profile") != MVP_PROFILE.as_posix():
        raise ValueError(f"{mode} integration must select the frozen MVP profile")
    profile = read_object(profile_path)
    if profile.get("scope") != "dev" or profile.get("id") != "consensus-fast-dev-v5":
        raise ValueError("unexpected MVP profile identity")
    if config.get("profile_sha256") != digest_paths(profile_path.parent):
        raise ValueError(f"{mode} profile differs from its frozen digest")
    components = OFFICIAL_COMPONENTS if mode == "official" else DEV_COMPONENTS
    return profile_ready(profile) and all(
        config.get("components", {}).get(name) == "ready" for name in components)


def dev_pipeline_ready(root: Path) -> bool:
    """Compatibility wrapper for callers that explicitly select local dev mode."""
    return pipeline_ready(root, "dev")

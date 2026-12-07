# Locked grading image inputs

`bash scripts/setup.sh` calls `verifier/setup_tools.sh` to prepare the grading
image. Setup needs Docker, Python 3, curl, and network access to the pinned public
base and package archives. No private registry account or package token is needed.
Grading uses the verified local image and never downloads or builds a replacement.

## What is fixed

| Input | Record |
| --- | --- |
| Linux/amd64 Ubuntu base | Image digest in `verifier/Dockerfile` and `verifier/IMAGE.json` |
| Ubuntu package archives | Exact snapshot URLs, SHA-256, sizes, versions, and architectures in `verifier/IMAGE.json` |
| Complete installed package inventory | `verifier/IMAGE_PACKAGES.tsv`, also hashed by the manifest |
| Offline installation recipe | `verifier/Dockerfile` |
| Accepted local image | `.cache/grader-image.json`, binding the image ID, platform, inventory, and build inputs |

The package lock records provenance from signed Ubuntu release metadata and package
indexes. The manifest, recipe, and setup/selection code are part of the frozen
contract digest. Participants must not change them.

## Setup and selection

Setup validates the lock and inventory, checks the Docker daemon's platform, and
checks every package's size and SHA-256 before building. The build context contains
only the recipe, verified archives, checksum list, and expected inventory, with no
candidate source or host credentials. Docker builds without network access. The
recipe rechecks archive hashes before installing the explicit local files, with
package repositories disabled, and checks the complete resulting inventory.

Only successful setup writes the image receipt. Repeated setup reuses a validated
image; a failed setup does not leave an old receipt authorized. Before each graded
container starts, the verifier checks the current lock/recipe, receipt, platform,
image ID, and build-input label without executing image code. Missing or stale
inputs return `unavailable`; rerun setup on the selected organizer revision.
Toolchain and dependency artifact checks are separate and remain required.

## Reproducibility and limits

Reproducibility means the same authenticated base, package bytes, installed
inventory, and recipe. The local Docker image ID may differ because package
configuration and Docker builders can write different timestamps or metadata.
An image receipt is not a proof of compiler correctness and does not authenticate
an adversarial host or Docker daemon; those are trusted components.

Setup caches package archives under `.cache/grader-packages/`. Missing archives
can be downloaded when a rebuild is needed; an already verified image can be used
without the full package cache. Corrupt or unexpected cached inputs are rejected.
Upstream availability and local disk capacity remain prerequisites. See
[setup inputs](grader.md#setup-inputs) and [the threat model](THREAT-MODEL.md).

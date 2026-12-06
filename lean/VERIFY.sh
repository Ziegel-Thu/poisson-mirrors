#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if [[ "${SKIP_CACHE:-0}" != 1 ]]; then lake exe cache get; fi
lake build +Q32MainReleaseAudit +ProjectAudit +Q32CoefficientFinalAudit +Q32FullReleaseAudit +Q32FiniteMirrorDeliveryAudit

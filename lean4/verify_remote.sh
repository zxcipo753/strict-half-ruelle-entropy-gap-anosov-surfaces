#!/usr/bin/env bash
set -euo pipefail
[[ $(pwd -P) == /root/lean_work/PUB103_AnosovSurface_Deep_L248 ]]
export PATH=/root/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH
if [[ ${1:-} != --pinned ]]; then
  exec nice -n 15 env LEAN_NUM_THREADS=6 LAKE_JOBS=6 RAYON_NUM_THREADS=6 \
    CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    bash verify_remote.sh --pinned
fi
python3 -Bu verify_remote.py
python3 -B audit_export.py
xz -T4 -2 -kf SurfaceGap.ndjson
sha256sum SurfaceGap.ndjson.xz >logs/compressed.sha256
sha256sum -c logs/compressed.sha256
xz -dc SurfaceGap.ndjson.xz | sha256sum >logs/roundtrip.sha256
test "$(cut -d' ' -f1 logs/roundtrip.sha256)" = "$(cut -d' ' -f1 logs/export.sha256)"
sha256sum -c logs/export.sha256
rm -- SurfaceGap.ndjson
python3 -B seal.py
sha256sum -c --quiet SHA256SUMS
python3 -B check_bundle.py

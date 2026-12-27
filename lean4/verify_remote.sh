#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=4 LAKE_JOBS=4 RAYON_NUM_THREADS=4
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -Bu verify_remote.py
python3 -B audit_export.py
xz -T4 -2 -k SurfaceGap.ndjson
sha256sum SurfaceGap.ndjson.xz >logs/compressed.sha256
sha256sum -c logs/compressed.sha256
xz -dc SurfaceGap.ndjson.xz | sha256sum >logs/roundtrip.sha256
test "$(cut -d' ' -f1 logs/roundtrip.sha256)" = "$(cut -d' ' -f1 logs/export.sha256)"
sha256sum -c logs/export.sha256
rm -- SurfaceGap.ndjson
python3 -B seal.py
sha256sum -c --quiet SHA256SUMS
python3 -B check_bundle.py

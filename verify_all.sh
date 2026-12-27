#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Complete read-only clean-room verification pipeline:
#   0. Pre-run MANIFEST.sha256 LF-only framing, lexical normpath symlink rejection,
#      exact regular-file & directory inventory (ignores root .git/ for public clones,
#      rejects unexpected empty directories), standard umask-compatible permission check
#      (accepts 0644/0664 & 0755/0775, rejects world-writable/special modes),
#      strict decimal < 10,000,000-byte size check, optional EXPECTED_MANIFEST_SHA256
#      anchor (rejects blank/malformed values), and direct Python O_NONBLOCK|O_NOFOLLOW
#      SHA-256 verification (rejects FIFOs)
#   1. Layer 1: Pure Zero-Mathlib Lean 4.36.0 across 3 independent proof kernels in 4 runs
#               (lake --wfail build, leanchecker --fresh, nanoda_bin, con-ron --verified)
#               + live Lean-evaluated PrintConstants.lean export
#   2. Layer 2: Dual independent zero-float verifiers against live Lean-evaluated constants
#               (a) C++17 verifier (-O3 == ASan/UBSan == receipts/verifiers/kstrong_cpp_receipt.json)
#               (b) Pure Python stdlib verifier (-O -B == -B == receipts/verifiers/kstrong_python_receipt.json)
#               (c) Cross-verifier exact payload parity check
#   3. Layer 3: Adversarial tamper, manifest security, & deep text/PDF hygiene suite
#               (run under BOTH python3 -O -B and python3 -B)
#   4. Layer 4: 2/2 bit-exact deterministic Tectonic PDF reproducibility & 0-warning check
#   5. Post-run MANIFEST.sha256 inventory, O_NONBLOCK|O_NOFOLLOW hash, & INIT==FINAL continuity
set -euo pipefail
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
if [ -n "${PYTHON_BIN:-}" ] && [ -x "$PYTHON_BIN" ]; then
  PY="$PYTHON_BIN"
elif [ -x "$HOME/.local/bin/python3" ]; then
  PY="$HOME/.local/bin/python3"
else
  PY="python3"
fi

resolve_bin() {
  local env_val="$1"
  local name="$2"
  if [ -n "$env_val" ] && [ -x "$env_val" ]; then
    echo "$env_val"
    return 0
  fi
  if command -v "$name" >/dev/null 2>&1; then
    command -v "$name"
    return 0
  fi
  if [ -x "$HOME/.local/bin/$name" ]; then
    echo "$HOME/.local/bin/$name"
    return 0
  fi
  echo "ERROR: Could not locate required binary: $name" >&2
  exit 1
}

resolve_cxx() {
  if [ -n "${CXX_BIN:-}" ] && [ -x "$CXX_BIN" ]; then
    echo "$CXX_BIN"
    return 0
  fi
  if command -v clang++ >/dev/null 2>&1; then
    command -v clang++
    return 0
  fi
  if command -v g++ >/dev/null 2>&1; then
    command -v g++
    return 0
  fi
  echo "ERROR: Could not locate C++17 compiler (clang++ or g++)." >&2
  exit 1
}

sha256_regular_file() {
  local target_file="$1"
  "$PY" -O -B - "$target_file" << "PYEOF"
import hashlib, os, stat, sys
p = sys.argv[1]
lst = os.lstat(p)
if not stat.S_ISREG(lst.st_mode) or stat.S_ISLNK(lst.st_mode):
    raise RuntimeError(f"Not a regular non-symlink file: {p}")
flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
fd = os.open(p, flags)
try:
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode):
        raise RuntimeError(f"Opened fd is not a regular file: {p}")
    h = hashlib.sha256()
    while True:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        h.update(chunk)
finally:
    os.close(fd)
print(h.hexdigest())
PYEOF
}

verify_manifest_and_inventory() {
  local target_root="$1"

  "$PY" -O -B - "$target_root" << "PYEOF"
import hashlib, os, pathlib, re, stat, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def check_safe_mode(st_mode, path_obj, is_dir):
    perm = stat.S_IMODE(st_mode)
    require((perm & 0o7002) == 0,
            f"Unsafe world-writable or special mode ({oct(perm)}) on {path_obj}")
    if is_dir:
        require((perm & 0o500) == 0o500,
                f"Directory lacks owner read/traverse bits ({oct(perm)}): {path_obj}")
    else:
        require((perm & 0o400) == 0o400,
                f"File lacks owner read bit ({oct(perm)}): {path_obj}")

def read_regular_file_bytes(path_obj):
    lst = os.lstat(path_obj)
    require(stat.S_ISREG(lst.st_mode) and not stat.S_ISLNK(lst.st_mode),
            f"Target is not a regular non-symlink file: {path_obj}")
    check_safe_mode(lst.st_mode, path_obj, is_dir=False)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path_obj), flags)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), f"Opened fd is not a regular file: {path_obj}")
        chunks = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks), st.st_size
    finally:
        os.close(fd)

raw_arg = sys.argv[1]
lexical_root = os.path.normpath(os.path.abspath(raw_arg))
rst = os.lstat(lexical_root)
require(stat.S_ISDIR(rst.st_mode) and not stat.S_ISLNK(rst.st_mode),
        f"Target root is not a real non-symlink directory: {lexical_root}")
check_safe_mode(rst.st_mode, lexical_root, is_dir=True)
root = pathlib.Path(lexical_root)

manifest_path = root / "MANIFEST.sha256"
manifest_bytes, manifest_size = read_regular_file_bytes(manifest_path)

manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
anchor_env = os.environ.get("EXPECTED_MANIFEST_SHA256")
if anchor_env is not None:
    require(
        re.fullmatch(r"[0-9a-f]{64}", anchor_env) is not None,
        f"Malformed EXPECTED_MANIFEST_SHA256 (must be exactly 64 lowercase hex chars when set): {anchor_env!r}",
    )
    require(
        manifest_sha == anchor_env,
        f"MANIFEST.sha256 anchor mismatch: got {manifest_sha} expected {anchor_env}",
    )
    anchored_str = "yes"
else:
    anchored_str = "no"

require(len(manifest_bytes) > 0, "Empty MANIFEST.sha256")
require(b"\r" not in manifest_bytes, "Non-LF CR character forbidden in MANIFEST.sha256")
require(manifest_bytes.endswith(b"\n"), "MANIFEST.sha256 must be LF-terminated")

manifest_text = manifest_bytes.decode("utf-8")
FORBIDDEN_SEPS = ("\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029")
for sep in FORBIDDEN_SEPS:
    require(sep not in manifest_text, f"Non-LF line separator {sep!r} forbidden in MANIFEST.sha256")

raw_lines = manifest_text[:-1].split("\n")
require(len(raw_lines) > 0, "Empty MANIFEST.sha256")

line_pat = re.compile(r"^([0-9a-f]{64})  ([^\x00-\x1f\x7f]+)$")
listed = []
expected_digests = {}
expected_dirs = set()
for idx, ln in enumerate(raw_lines, 1):
    require(len(ln) > 0, f"Blank line forbidden in MANIFEST.sha256 at line {idx}")
    m = line_pat.match(ln)
    require(m is not None, f"Malformed MANIFEST.sha256 line {idx}: {ln!r}")
    digest_hex, rel = m.group(1), m.group(2)
    require(not rel.startswith("/") and not rel.endswith("/") and "//" not in rel,
            f"Unsafe path in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "-", f"Forbidden dash relative path - in MANIFEST.sha256 line {idx}")
    parts = pathlib.PurePosixPath(rel).parts
    require(len(parts) > 0, f"Empty path components in MANIFEST.sha256 line {idx}")
    for comp in parts:
        require(comp not in (".", "..", "-") and not comp.startswith("-"),
                f"Unsafe path component {comp!r} in MANIFEST.sha256 line {idx}: {rel!r}")
        require(comp != "__pycache__",
                f"Forbidden Python bytecode cache directory (__pycache__) in MANIFEST.sha256 line {idx}: {rel!r}")
    require(not rel.lower().endswith((".pyc", ".pyo")),
            f"Forbidden Python bytecode file (*.pyc/*.pyo) in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "MANIFEST.sha256", "MANIFEST.sha256 must not list itself")
    listed.append(rel)
    require(rel not in expected_digests, f"Duplicate file entry in MANIFEST.sha256: {rel!r}")
    expected_digests[rel] = digest_hex
    for k in range(1, len(parts)):
        expected_dirs.add("/".join(parts[:k]))

require(listed == sorted(listed), "MANIFEST.sha256 entries are not canonically sorted")

def on_walk_error(err):
    raise RuntimeError(f"Filesystem traversal error during manifest verification: {err}")

actual = []
actual_dirs = set()
total_bytes = manifest_size
for dirpath, dirnames, filenames in os.walk(root, onerror=on_walk_error, followlinks=False):
    dp = pathlib.Path(dirpath)
    # Ignore top-level .git ONLY if it is a real non-symlink directory
    if dp == root and ".git" in dirnames:
        git_st = os.lstat(root / ".git")
        if stat.S_ISDIR(git_st.st_mode) and not stat.S_ISLNK(git_st.st_mode):
            dirnames.remove(".git")
    for dname in list(dirnames):
        full_d = dp / dname
        require(dname != "__pycache__",
                f"Forbidden Python bytecode cache directory (__pycache__) in release bundle: {full_d}")
        dst = os.lstat(full_d)
        require(stat.S_ISDIR(dst.st_mode) and not stat.S_ISLNK(dst.st_mode),
                f"Forbidden non-directory or symlink directory in release bundle: {full_d}")
        check_safe_mode(dst.st_mode, full_d, is_dir=True)
        actual_dirs.add(full_d.relative_to(root).as_posix())
    for fname in filenames:
        full_f = dp / fname
        require(not fname.lower().endswith((".pyc", ".pyo")),
                f"Forbidden Python bytecode file (*.pyc/*.pyo) in release bundle: {full_f}")
        fst = os.lstat(full_f)
        require(stat.S_ISREG(fst.st_mode) and not stat.S_ISLNK(fst.st_mode),
                f"Forbidden symlink or non-regular file in release bundle: {full_f}")
        check_safe_mode(fst.st_mode, full_f, is_dir=False)
        rel = full_f.relative_to(root).as_posix()
        if rel == "MANIFEST.sha256":
            continue
        actual.append(rel)
        total_bytes += fst.st_size

require(total_bytes < 10_000_000,
        f"Release bundle exceeds strict decimal 10,000,000-byte limit: {total_bytes} bytes")

unexpected_dirs = sorted(actual_dirs - expected_dirs)
require(not unexpected_dirs, f"Unexpected empty or unlisted directory(ies) in release bundle: {unexpected_dirs}")

actual.sort()
nested_sha = [
    rel for rel in actual
    if rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
]
require(not nested_sha, f"Unexpected nested SHA/manifest file(s): {nested_sha}")
require(listed == actual,
        f"MANIFEST.sha256 inventory mismatch: unlisted={sorted(set(actual) - set(listed))}, "
        f"missing={sorted(set(listed) - set(actual))}")

mismatches = []
for rel in listed:
    full_f = root / rel
    raw, _ = read_regular_file_bytes(full_f)
    got = hashlib.sha256(raw).hexdigest()
    exp = expected_digests[rel]
    if got != exp:
        print(f"{rel}: FAILED", file=sys.stderr)
        mismatches.append((rel, exp, got))
require(not mismatches, f"SHA-256 verification FAILED for {len(mismatches)} file(s): {[x[0] for x in mismatches]}")

print(f"MANIFEST_EXACT_INVENTORY_OK: {len(actual)}/{len(actual)} regular files, {len(actual_dirs)} dirs, {total_bytes} bytes (< 10,000,000), anchored={anchored_str}, 0 unlisted, 0 empty dirs, 0 __pycache__/bytecode, 0 unsafe modes, 0 duplicates, 0 symlinks, 0 FIFOs, 0 nested manifests")
PYEOF
}

verify_receipts_and_parity() {
  local cpp_json="$1"
  local py_json="$2"
  cmp -s "$cpp_json" "$ROOT/receipts/verifiers/kstrong_cpp_receipt.json" \
    || { echo "ERROR: RECEIPT_MISMATCH: C++17 output does not match archived receipts/verifiers/kstrong_cpp_receipt.json!" >&2; exit 1; }
  cmp -s "$py_json" "$ROOT/receipts/verifiers/kstrong_python_receipt.json" \
    || { echo "ERROR: RECEIPT_MISMATCH: Python output does not match archived receipts/verifiers/kstrong_python_receipt.json!" >&2; exit 1; }

  "$PY" -O -B - "$cpp_json" "$py_json" << "PYEOF"
import json, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

c = json.load(open(sys.argv[1], encoding="utf-8"))
p = json.load(open(sys.argv[2], encoding="utf-8"))
require(c["verifier"] != p["verifier"], "Verifiers must identify distinctly")
require(c.get("mode") == "certification" and p.get("mode") == "certification",
        f"Verifier receipts must be certification mode (got cpp={c.get('mode')!r}, py={p.get('mode')!r})")
require(c["status"] == "PASS" and p["status"] == "PASS", "Verifier status not PASS")
c2 = {k: v for k, v in c.items() if k != "verifier"}
p2 = {k: v for k, v in p.items() if k != "verifier"}
require(c2 == p2, "C++17 and Python verifier receipts differ in payload!")
print("LAYER2_CROSS_VERIFIER_EXACT_PARITY_OK: C++17 (-O3 == ASan/UBSan) == Python (-O -B == -B) == archived receipts")
PYEOF
}

if [ "${1:-}" = "--check-manifest-only" ]; then
  shift
  TARGET_DIR="${1:-$ROOT}"
  verify_manifest_and_inventory "$TARGET_DIR"
  exit 0
fi

EXPECTED_TAMPER_ROSTER_SHA256="70c3fe771644e164b19715fc0a68ed3c4c950bd7eac19cc68e6266f7963c1ab7"

verify_tamper_roster() {
  local opt_json="$1"
  local std_json="$2"
  "$PY" -O -B - "$opt_json" "$std_json" "$EXPECTED_TAMPER_ROSTER_SHA256" << "PYEOF"
import hashlib, json, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

j_opt = json.load(open(sys.argv[1], encoding="utf-8"))
j_std = json.load(open(sys.argv[2], encoding="utf-8"))
expected_roster_sha256 = sys.argv[3]

require(
    j_opt.get("python_optimized") is True,
    f"Tamper suite opt report must have python_optimized=True, got {j_opt.get('python_optimized')!r}",
)
require(
    j_std.get("python_optimized") is False,
    f"Tamper suite std report must have python_optimized=False, got {j_std.get('python_optimized')!r}",
)

for label, j in (("opt", j_opt), ("std", j_std)):
    require(j.get("status") == "PASS", f"Tamper suite {label} status != PASS")
    require(j.get("total_controls") == 140 and j.get("expected_total_controls") == 140,
            f"Tamper suite {label} total_controls mismatch: {j.get('total_controls')}")
    require(j.get("positive_controls") == 15 and j.get("expected_positive_controls") == 15,
            f"Tamper suite {label} positive_controls mismatch: {j.get('positive_controls')}")
    require(j.get("negative_controls") == 125 and j.get("expected_negative_controls") == 125,
            f"Tamper suite {label} negative_controls mismatch: {j.get('negative_controls')}")
    ctrls = j.get("controls", [])
    names = [c["control"] for c in ctrls]
    require(len(ctrls) == 140 and len(set(names)) == 140, f"Tamper suite {label} control uniqueness failed")
    require(all(c.get("status") == "PASS" for c in ctrls), f"Tamper suite {label} had non-PASS control")
    recomputed = hashlib.sha256(
        json.dumps(sorted([c["control"], c["kind"]] for c in ctrls), separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    require(
        recomputed == expected_roster_sha256,
        f"Tamper suite {label} recomputed roster_sha256 mismatch: got {recomputed}, expected {expected_roster_sha256}",
    )
    require(
        j.get("roster_sha256") == expected_roster_sha256,
        f"Tamper suite {label} reported roster_sha256 mismatch: got {j.get('roster_sha256')}, expected {expected_roster_sha256}",
    )

require(j_opt["roster_sha256"] == j_std["roster_sha256"] == expected_roster_sha256,
        "Tamper suite roster_sha256 mismatch between -O -B and -B")
require(
    {(c["control"], c["kind"]) for c in j_opt["controls"]} == {(c["control"], c["kind"]) for c in j_std["controls"]},
    "Tamper suite executed control roster differs between -O -B and -B",
)
print(f"LAYER3_TAMPER_ROSTER_VERIFIED_OK: 140/140 unique controls (15 pos + 125 neg), opt(True) != std(False), pinned roster_sha256={expected_roster_sha256[:16]}")
PYEOF
}

if [ "${1:-}" = "--check-receipts-only" ]; then
  if [ "$#" -ne 3 ]; then
    echo "Usage: $0 --check-receipts-only <cpp_json> <py_json>" >&2
    exit 2
  fi
  verify_receipts_and_parity "$2" "$3"
  exit 0
fi

if [ "${1:-}" = "--check-tamper-roster-only" ]; then
  if [ "$#" -ne 3 ]; then
    echo "Usage: $0 --check-tamper-roster-only <opt_json> <std_json>" >&2
    exit 2
  fi
  verify_tamper_roster "$2" "$3"
  exit 0
fi

TECTONIC="$(resolve_bin "${TECTONIC_BIN:-}" tectonic)"
CXX="$(resolve_cxx)"
ANCHORED_FLAG="no"
if [ -n "${EXPECTED_MANIFEST_SHA256+x}" ]; then
  ANCHORED_FLAG="yes"
fi

TMP_BASE="$("$PY" -O -B -c 'import os, tempfile; print(os.path.realpath(tempfile.gettempdir()))')"
TMP_WORK="$(mktemp -d "$TMP_BASE/kstrong_threshold_verify_all.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

echo "=== [0/5] Pre-run MANIFEST.sha256 inventory, permission, size, & O_NONBLOCK|O_NOFOLLOW hash check ==="
verify_manifest_and_inventory "$ROOT"
INIT_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"

echo "=== [1/5] Layer 1: Pure Zero-Mathlib Lean 4.36.0 (3 independent proof kernels across 4 runs) ==="
LEAN_CONSTANTS="$TMP_WORK/lean_constants.txt"
PYTHON_BIN="$PY" "$ROOT/lean/verify_lean.sh" --export-constants "$LEAN_CONSTANTS"

echo "=== [2/5] Layer 2: Dual independent zero-float verifiers against live Lean-evaluated constants ==="
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror "$ROOT/verifiers/verify_kstrong_cpp.cpp" -o "$TMP_WORK/verify_kstrong_o3"
"$CXX" -std=c++17 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror \
  "$ROOT/verifiers/verify_kstrong_cpp.cpp" -o "$TMP_WORK/verify_kstrong_san"

"$TMP_WORK/verify_kstrong_o3" --constants "$LEAN_CONSTANTS" --receipt "$TMP_WORK/cpp_o3.json" 2> "$TMP_WORK/cpp_o3.err"
if [ -s "$TMP_WORK/cpp_o3.err" ]; then
  echo "ERROR: C++17 -O3 verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/cpp_o3.err" >&2; exit 1
fi
"$TMP_WORK/verify_kstrong_san" --constants "$LEAN_CONSTANTS" --receipt "$TMP_WORK/cpp_san.json" 2> "$TMP_WORK/cpp_san.err"
if [ -s "$TMP_WORK/cpp_san.err" ]; then
  echo "ERROR: C++17 ASan/UBSan verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/cpp_san.err" >&2; exit 1
fi
cmp -s "$TMP_WORK/cpp_o3.json" "$TMP_WORK/cpp_san.json" \
  || { echo "ERROR: C++17 -O3 and ASan/UBSan outputs differ!" >&2; exit 1; }

"$PY" -O -B "$ROOT/verifiers/verify_kstrong_python.py" \
  --constants "$LEAN_CONSTANTS" --receipt "$TMP_WORK/py_opt.json" 2> "$TMP_WORK/py_opt.err"
if [ -s "$TMP_WORK/py_opt.err" ]; then
  echo "ERROR: Python -O -B verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/py_opt.err" >&2; exit 1
fi
"$PY" -B "$ROOT/verifiers/verify_kstrong_python.py" \
  --constants "$LEAN_CONSTANTS" --receipt "$TMP_WORK/py_std.json" 2> "$TMP_WORK/py_std.err"
if [ -s "$TMP_WORK/py_std.err" ]; then
  echo "ERROR: Python -B verifier wrote unexpected stderr:" >&2; cat "$TMP_WORK/py_std.err" >&2; exit 1
fi
cmp -s "$TMP_WORK/py_opt.json" "$TMP_WORK/py_std.json" \
  || { echo "ERROR: Python -O -B and -B outputs differ!" >&2; exit 1; }

verify_receipts_and_parity "$TMP_WORK/cpp_o3.json" "$TMP_WORK/py_opt.json"

echo "=== [3/5] Layer 3: Adversarial tamper, manifest security, & deep text/PDF hygiene suite (both -O -B and -B) ==="
OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}" "$PY" -O -B "$ROOT/audit/tamper_suite.py" \
  --bundle-root "$ROOT" \
  --out-json "$TMP_WORK/tamper_opt.json"
OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}" "$PY" -B "$ROOT/audit/tamper_suite.py" \
  --bundle-root "$ROOT" \
  --out-json "$TMP_WORK/tamper_std.json"

verify_tamper_roster "$TMP_WORK/tamper_opt.json" "$TMP_WORK/tamper_std.json"

echo "=== [4/5] Layer 4: 2/2 bit-exact deterministic Tectonic PDF & 0-warning check ==="
mkdir -p "$TMP_WORK/pdf1" "$TMP_WORK/pdf2"
cp "$ROOT/paper/kstrong_orientation_threshold_cert.tex" "$TMP_WORK/pdf1/"
cp "$ROOT/paper/kstrong_orientation_threshold_cert.tex" "$TMP_WORK/pdf2/"

(cd "$TMP_WORK/pdf1" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --reruns 2 --keep-logs kstrong_orientation_threshold_cert.tex) \
  > "$TMP_WORK/tectonic_run1_stdout.log" 2>&1
(cd "$TMP_WORK/pdf2" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --reruns 2 --keep-logs kstrong_orientation_threshold_cert.tex) \
  > "$TMP_WORK/tectonic_run2_stdout.log" 2>&1

cmp -s "$TMP_WORK/pdf1/kstrong_orientation_threshold_cert.pdf" "$TMP_WORK/pdf2/kstrong_orientation_threshold_cert.pdf" \
  || { echo "ERROR: Tectonic PDF builds 1 and 2 are NOT bit-exact!" >&2; exit 1; }
cmp -s "$TMP_WORK/pdf1/kstrong_orientation_threshold_cert.pdf" "$ROOT/paper/kstrong_orientation_threshold_cert.pdf" \
  || { echo "ERROR: Fresh Tectonic PDF does NOT match archived paper/kstrong_orientation_threshold_cert.pdf!" >&2; exit 1; }

for englog in \
  "$TMP_WORK/pdf1/kstrong_orientation_threshold_cert.log" \
  "$TMP_WORK/pdf2/kstrong_orientation_threshold_cert.log"; do
  if [ ! -s "$englog" ]; then
    echo "ERROR: Missing or empty Tectonic --keep-logs engine log: $englog" >&2
    exit 1
  fi
done
for logf in \
  "$TMP_WORK/tectonic_run1_stdout.log" \
  "$TMP_WORK/tectonic_run2_stdout.log" \
  "$TMP_WORK/pdf1/kstrong_orientation_threshold_cert.log" \
  "$TMP_WORK/pdf2/kstrong_orientation_threshold_cert.log"; do
  "$PY" -O -B - "$logf" << "PYEOF"
import re, sys

log_path = sys.argv[1]
benign_infwarerr = re.compile(r"^Package: infwarerr [0-9/]+ v[0-9.]+ Providing info/warning/error messages \(HO\)$")
warn_pat = re.compile(
    r"warning|token not allowed|missing character|overfull|underfull|undefined reference|multiply-defined|rerun to get",
    re.IGNORECASE,
)
bad_lines = []
with open(log_path, encoding="utf-8", errors="replace") as fh:
    for lineno, raw in enumerate(fh, 1):
        line = raw.rstrip("\r\n")
        if benign_infwarerr.match(line):
            continue
        if warn_pat.search(line):
            bad_lines.append(f"{log_path}:{lineno}: {line}")
if bad_lines:
    for b in bad_lines[:20]:
        print(b, file=sys.stderr)
    raise RuntimeError(f"LaTeX/Tectonic warning, hyperref issue, or box issue detected in {log_path} ({len(bad_lines)} hit(s))")
PYEOF
done
PDF_SHA="$(sha256_regular_file "$ROOT/paper/kstrong_orientation_threshold_cert.pdf")"
echo "PDF_REPRODUCIBILITY_2OF2_BIT_EXACT_ZERO_WARNINGS: PASS (sha256=$PDF_SHA)"

echo "=== [5/5] Post-run MANIFEST.sha256 hash, continuity, & exact inventory verification ==="
verify_manifest_and_inventory "$ROOT"
FINAL_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"
if [ "$INIT_MANIFEST_SHA256" != "$FINAL_MANIFEST_SHA256" ]; then
  echo "ERROR: MANIFEST.sha256 changed during read-only run ($INIT_MANIFEST_SHA256 != $FINAL_MANIFEST_SHA256)" >&2
  exit 1
fi
echo "MANIFEST_DIGEST_CONTINUITY_OK: $FINAL_MANIFEST_SHA256 (anchored=$ANCHORED_FLAG)"
echo "=== ALL VERIFICATION GATES PASSED (100% READ-ONLY CLEAN-ROOM REPLAY, anchored=$ANCHORED_FLAG) ==="

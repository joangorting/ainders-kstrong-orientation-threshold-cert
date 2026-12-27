#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Read-only clean-room Layer 1 Lean 4.36.0 verifier across 3 independent proof kernels in 4 runs:
#   Run 1: lake --wfail build KStrongThresholdCert
#   Gate 2: Strict #print axioms check (all 45 exported root declarations, no axioms outside
#           {propext, Classical.choice, Quot.sound}) + CheckStatements.lean statement-fidelity gate
#           + DumpEnvInventory.lean compiled-environment complete-library inventory & axiom audit
#   Run 2: leanchecker --fresh -v KStrongThresholdCert
#   Run 3: nanoda_bin (independent Rust kernel — 4,198 declarations covering 100% of 247 thms & 95 defs)
#   Run 4: con-ron --verified --jobs=2 (independent verified Rust kernel — 3,908 top-level declarations)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
BUNDLE_ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
export PYTHONDONTWRITEBYTECODE=1

check_source_hygiene() {
  local target_dir="$1"
  "$PYTHON_BIN" -O -B - "$target_dir" << 'PYHYG'
from pathlib import Path
import re, sys

root = Path(sys.argv[1])
lean_files = sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts)
if len(lean_files) < 16:
    raise RuntimeError(f"Expected >= 16 Lean files, got {len(lean_files)}")


def strip_lean_comments_and_literals(src: str, path: Path, is_lib: bool) -> str:
    # Recursive Lean 4 state-machine lexer stripping `--` line comments, nested
    # `/- ... -/` block comments, and string/char literals safely while recursively
    # lexing interpolated `{...}` expressions (including nested `"..."` strings)
    # and rejecting raw string literals (`r"..."`, `r#"..."#`) in library files.
    out: list[str] = []
    n = len(src)

    def scan_string(i: int, is_interp: bool) -> int:
        out.append(" ")
        i += 1
        while i < n:
            if src[i] == "\\":
                if i + 1 < n and src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if src[i] == "\"":
                out.append(" ")
                return i + 1
            if is_interp and src[i] == "{":
                out.append(" ")
                i = scan_code(i + 1, end_on_rbrace=True)
                out.append(" ")
                continue
            if src[i] == "\n":
                out.append("\n")
            i += 1
        raise RuntimeError(f"SOURCE_HYGIENE_FAIL: Unterminated string literal in {path}")

    def scan_code(i: int, end_on_rbrace: bool) -> int:
        brace_depth = 0
        while i < n:
            ch = src[i]
            if end_on_rbrace:
                if ch == "{":
                    brace_depth += 1
                    out.append(ch)
                    i += 1
                    continue
                if ch == "}":
                    if brace_depth == 0:
                        return i + 1
                    brace_depth -= 1
                    out.append(ch)
                    i += 1
                    continue
            if ch == "-" and i + 1 < n and src[i + 1] == "-":
                i += 2
                while i < n and src[i] != "\n":
                    i += 1
                if i < n and src[i] == "\n":
                    out.append("\n")
                    i += 1
                continue
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                depth = 1
                i += 2
                out.append(" ")
                while i < n and depth > 0:
                    if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                        depth += 1
                        i += 2
                    elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                        depth -= 1
                        i += 2
                    else:
                        if src[i] == "\n":
                            out.append("\n")
                        i += 1
                if depth != 0:
                    raise RuntimeError(f"SOURCE_HYGIENE_FAIL: Unterminated block comment in {path}")
                out.append(" ")
                continue
            if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
                j = i + 1
                while j < n and src[j] == "#":
                    j += 1
                if j < n and src[j] == "\"":
                    if is_lib:
                        raise RuntimeError(f"SOURCE_HYGIENE_FAIL: Forbidden raw string literal in {path}")
                    hashes = j - (i + 1)
                    k = j + 1
                    closing = "\"" + ("#" * hashes)
                    end_idx = src.find(closing, k)
                    if end_idx == -1:
                        raise RuntimeError(f"SOURCE_HYGIENE_FAIL: Unterminated raw string literal in {path}")
                    for c_nl in src[k:end_idx]:
                        if c_nl == "\n":
                            out.append("\n")
                    out.append(" ")
                    i = end_idx + len(closing)
                    continue
            if ch == "\"":
                is_interp = i >= 2 and src[i - 1] == "!" and (src[i - 2].isalpha() or src[i - 2] == "_")
                i = scan_string(i, is_interp)
                continue
            if ch == "'":
                prev_is_ident = i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'")
                if not prev_is_ident:
                    if i + 1 < n and src[i + 1] == "\\":
                        j = i + 2
                        if j < n:
                            if src[j] == "x" and j + 3 < n and src[j + 3] == "'":
                                out.append(" ")
                                i = j + 4
                                continue
                            if src[j] == "u" and j + 5 < n and src[j + 5] == "'":
                                out.append(" ")
                                i = j + 6
                                continue
                            if j + 1 < n and src[j + 1] == "'":
                                out.append(" ")
                                i = j + 2
                                continue
                    elif i + 2 < n and src[i + 1] not in ("\n", "\r", "'") and src[i + 2] == "'":
                        out.append(" ")
                        i += 3
                        continue
            out.append(ch)
            i += 1
        if end_on_rbrace:
            raise RuntimeError(f"SOURCE_HYGIENE_FAIL: Unterminated string interpolation in {path}")
        return i

    scan_code(0, end_on_rbrace=False)
    return "".join(out)


forbidden_all = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\bsorryAx\b"), "sorryAx"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bFloat\b"), "Float"),
    (re.compile(r"\baxiom\b"), "custom axiom"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"implemented_by"), "implemented_by"),
]

forbidden_lib = [
    (re.compile(r"\u00ab"), "guillemet_identifier"),
    (re.compile(r"\bset_option\b"), "set_option"),
    (re.compile(r"\bmacro_rules\b"), "macro_rules"),
    (re.compile(r"\bmacro\b"), "macro"),
    (re.compile(r"\bsyntax\b"), "syntax"),
    (re.compile(r"\bdeclare_syntax_cat\b"), "declare_syntax_cat"),
    (re.compile(r"\bnotation\b"), "notation"),
    (re.compile(r"\b(?:infix|infixl|infixr|prefix|postfix)\b"), "operator_notation"),
    (re.compile(r"\belab(?:_rules)?\b"), "elab"),
    (re.compile(r"\binstance\b"), "instance"),
    (re.compile(r"\battribute\b"), "attribute"),
    (re.compile(r"@\["), "attribute_bracket"),
    (re.compile(r"\brun_cmd\b"), "run_cmd"),
    (re.compile(r"\brun_meta\b"), "run_meta"),
    (re.compile(r"\brun_elab\b"), "run_elab"),
    (re.compile(r"#eval\b"), "#eval"),
    (re.compile(r"\binitialize\b"), "initialize"),
    (re.compile(r"\bbuiltin_initialize\b"), "builtin_initialize"),
    (re.compile(r"\bregister_simp_attr\b"), "register_simp_attr"),
    (re.compile(r"\bimport\s+Lean\b"), "import Lean"),
]

lib_import_ok = re.compile(r"^\s*import\s+KStrongThresholdCert\.[A-Za-z_][A-Za-z0-9_]*\s*$")
runner_import_ok = re.compile(r"^\s*import\s+KStrongThresholdCert\s*$")
env_dumper_import_ok = re.compile(r"^\s*import\s+(?:Lean|KStrongThresholdCert)\s*$")
import_word = re.compile(r"\bimport\b")

for path in lean_files:
    rel = path.relative_to(root).as_posix()
    is_lib = rel == "KStrongThresholdCert.lean" or rel.startswith("KStrongThresholdCert/")
    raw = path.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_literals(raw, path, is_lib=is_lib)
    for pat, label in forbidden_all:
        if pat.search(stripped):
            raise RuntimeError(f"SOURCE_HYGIENE_FAIL: Forbidden token {label!r} in {path}")
    for lineno, line in enumerate(stripped.splitlines(), 1):
        if import_word.search(line):
            if is_lib:
                allowed = lib_import_ok
            elif rel == "DumpEnvInventory.lean":
                allowed = env_dumper_import_ok
            else:
                allowed = runner_import_ok
            if not allowed.match(line):
                raise RuntimeError(
                    f"SOURCE_HYGIENE_FAIL: Disallowed import in {path}:{lineno}: {line.strip()!r}"
                )
    if is_lib:
        for pat, label in forbidden_lib:
            if pat.search(stripped):
                raise RuntimeError(
                    f"SOURCE_HYGIENE_FAIL: Forbidden library token {label!r} in {path}"
                )
print(f"SOURCE_HYGIENE_OK: {len(lean_files)} Lean files scanned via recursive state-machine lexer, strict import allowlist & zero forbidden tokens.")
PYHYG
}

check_kernel_counts() {
  local nd_log="$1"
  local na_log="$2"
  local cr_log="$3"
  "$PYTHON_BIN" -O -B - "$nd_log" "$na_log" "$cr_log" << 'PYEOF2'
import re, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

nd = open(sys.argv[1], encoding="utf-8").read()
na = open(sys.argv[2], encoding="utf-8").read()
cr = open(sys.argv[3], encoding="utf-8").read()

nd_matches = re.findall(
    r"NDJSON_STRUCTURAL_EXPORT_OK:\s*(\d+)/(\d+)\s+distinct target thms,\s*(\d+)/(\d+)\s+def targets verified,\s*"
    r"library_thms=(\d+)/(\d+),\s*library_defs=(\d+)/(\d+),\s*axioms=(\d+)\s*\(allowlist-checked\),\s*"
    r"unique_decls=(\d+),\s*top_level=(\d+),\s*ctors=(\d+),\s*recs=(\d+),\s*quots=(\d+)",
    nd,
)
na_matches = re.findall(r"Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors", na)
cr_matches = re.findall(r"accepted\s+(\d+)\s+declarations\s+\(--verified\)", cr)

require(len(nd_matches) == 1, f"KERNEL_COUNT_PARSE_ERROR: expected exactly 1 NDJSON summary record, got {len(nd_matches)}")
require(len(na_matches) == 1, f"KERNEL_COUNT_PARSE_ERROR: expected exactly 1 nanoda_bin summary record, got {len(na_matches)}")
require(len(cr_matches) == 1, f"KERNEL_COUNT_PARSE_ERROR: expected exactly 1 con-ron summary record, got {len(cr_matches)}")

(
    t_got, t_exp, d_got, d_exp,
    lib_t_got, lib_t_exp, lib_d_got, lib_d_exp,
    n_ax, u_decls, top_lvl, ctors, recs, quots,
) = map(int, nd_matches[0])
n_na = int(na_matches[0])
n_cr = int(cr_matches[0])

require(u_decls > 0 and top_lvl > 0 and n_na > 0 and n_cr > 0,
        f"KERNEL_COUNT_NONPOSITIVE: u_decls={u_decls}, top_lvl={top_lvl}, nanoda={n_na}, con-ron={n_cr}")
require(t_got == t_exp and t_exp == 44, f"KERNEL_TARGET_COVERAGE_ERROR: thm targets {t_got}/{t_exp} != 44/44")
require(d_got == d_exp and d_exp == 1, f"KERNEL_TARGET_COVERAGE_ERROR: def targets {d_got}/{d_exp} != 1/1")
require(lib_t_got == lib_t_exp and lib_t_exp == 247, f"KERNEL_LIBRARY_COVERAGE_ERROR: library_thms={lib_t_got}/{lib_t_exp} != 247/247")
require(lib_d_got == lib_d_exp and lib_d_exp == 95, f"KERNEL_LIBRARY_COVERAGE_ERROR: library_defs={lib_d_got}/{lib_d_exp} != 95/95")
require(n_na == u_decls, f"KERNEL_COUNT_MISMATCH: nanoda ({n_na}) != unique_decls ({u_decls})")
require(n_cr == top_lvl, f"KERNEL_COUNT_MISMATCH: con-ron ({n_cr}) != top_level ({top_lvl})")
require(
    n_na - n_cr == ctors + recs + quots,
    f"KERNEL_COUNT_DECOMPOSITION_MISMATCH: {n_na} - {n_cr} != {ctors}+{recs}+{quots}",
)
EXPECTED_NANODA = 4198
EXPECTED_CON_RON = 3908
EXPECTED_DIFF = 290
EXPECTED_CTORS = 153
EXPECTED_RECS = 133
EXPECTED_QUOTS = 4
require(
    n_na == EXPECTED_NANODA
    and n_cr == EXPECTED_CON_RON
    and (n_na - n_cr) == EXPECTED_DIFF
    and ctors == EXPECTED_CTORS
    and recs == EXPECTED_RECS
    and quots == EXPECTED_QUOTS,
    f"KERNEL_COUNT_EXACT_TOTAL_MISMATCH: expected nanoda={EXPECTED_NANODA}, con-ron={EXPECTED_CON_RON}, "
    f"diff={EXPECTED_DIFF} ({EXPECTED_CTORS}+{EXPECTED_RECS}+{EXPECTED_QUOTS}), "
    f"got nanoda={n_na}, con-ron={n_cr}, diff={n_na - n_cr} ({ctors}+{recs}+{quots})",
)
print(
    f"KERNEL_COUNT_DECOMPOSITION_OK: nanoda={n_na}, con-ron={n_cr}, "
    f"diff={n_na-n_cr} == ctors({ctors}) + recs({recs}) + quots({quots}), "
    f"library_coverage=247/247 thms + 95/95 defs (compiled-env bijection)"
)
PYEOF2
}

EXPORT_CONSTANTS_PATH=""
if [ "${1:-}" = "--check-source-hygiene" ]; then
  if [ "$#" -ne 2 ]; then
    echo "Usage: verify_lean.sh --check-source-hygiene <lean_dir>" >&2
    exit 1
  fi
  check_source_hygiene "$2"
  exit 0
elif [ "${1:-}" = "--check-kernel-counts" ]; then
  if [ "$#" -ne 4 ]; then
    echo "Usage: verify_lean.sh --check-kernel-counts <ndjson_log> <nanoda_log> <con_ron_log>" >&2
    exit 1
  fi
  check_kernel_counts "$2" "$3" "$4"
  exit 0
elif [ "${1:-}" = "--export-constants" ]; then
  if [ "$#" -ne 2 ]; then
    echo "Usage: verify_lean.sh --export-constants <out_path>" >&2
    exit 1
  fi
  EXPORT_CONSTANTS_PATH="$2"
elif [ "$#" -ne 0 ]; then
  echo "Unknown arguments: $*" >&2
  exit 2
fi

resolve_toolchain() {
  if [ -n "${LEAN_TOOLCHAIN_BIN:-}" ] && [ -x "$LEAN_TOOLCHAIN_BIN/lean" ]; then
    echo "$LEAN_TOOLCHAIN_BIN"
    return 0
  fi
  local tc="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  if [ -x "$tc/lean" ]; then
    echo "$tc"
    return 0
  fi
  echo "ERROR: Could not locate Lean 4.36.0 toolchain bin directory." >&2
  exit 1
}

TOOLCHAIN="$(resolve_toolchain)"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  if [ ! -x "$TOOLCHAIN/$bin" ]; then
    echo "ERROR: Missing required toolchain binary: $TOOLCHAIN/$bin" >&2
    exit 1
  fi
done

echo "=== [0/5] Source hygiene scan (zero sorry / sorryAx / admit / native_decide / Float / custom axiom / guillemets / raw strings / library metaprogramming) ==="
check_source_hygiene "$SCRIPT_DIR"

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/kstrong_threshold_lean_verify.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

OUT="$TMP_WORK/out"
mkdir -p "$OUT"

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"

WORK="$TMP_WORK/lean_proj"
mkdir -p "$WORK/KStrongThresholdCert"
cp "$SCRIPT_DIR/lean-toolchain" "$WORK/"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK/"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK/"
cp "$SCRIPT_DIR/KStrongThresholdCert.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckAxioms.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckStatements.lean" "$WORK/"
cp "$SCRIPT_DIR/DumpEnvInventory.lean" "$WORK/"
cp "$SCRIPT_DIR/PrintConstants.lean" "$WORK/"
cp "$SCRIPT_DIR"/KStrongThresholdCert/*.lean "$WORK/KStrongThresholdCert/"

: > "$OUT/summary.log"

echo "=== [1/5] Run 1 — Official Lean 4.36.0 kernel (lake --wfail build) ==="
EXPECTED_LEAN_VER="$(sed -E 's/^.*:v?([0-9.]+).*$/\1/' "$SCRIPT_DIR/lean-toolchain" | tr -d '[:space:]')"
"$TOOLCHAIN/lean" --version | tee "$OUT/toolchain.log"
echo "  checker binary digests (runtime SHA-256):" | tee -a "$OUT/toolchain.log"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  bin_sha="$("$PYTHON_BIN" -O -B -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$TOOLCHAIN/$bin")"
  printf "    %-12s sha256=%s\n" "$bin" "$bin_sha" | tee -a "$OUT/toolchain.log"
done
ACTUAL_LEAN_VER="$(sed -nE 's/^Lean \(version ([^,]+),.*$/\1/p' "$OUT/toolchain.log" | head -n 1)"
if [ "$ACTUAL_LEAN_VER" != "$EXPECTED_LEAN_VER" ]; then
  echo "ERROR: Lean toolchain mismatch! Expected literal version '${EXPECTED_LEAN_VER}', got '${ACTUAL_LEAN_VER}'" >&2
  exit 1
fi
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build KStrongThresholdCert) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/5] Strict axiom allowlist, statement fidelity, & compiled-env complete-library inventory ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) 2>&1 | tee "$OUT/axioms.log"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_axioms_output.py" "$OUT/axioms.log"
echo "GATE_2_AXIOMS_STRICT: PASS" | tee -a "$OUT/summary.log"
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckStatements.lean) 2>&1 | tee "$OUT/statements.log"
if [ -s "$OUT/statements.log" ]; then
  echo "ERROR: CheckStatements.lean produced unexpected output/warnings:" >&2
  cat "$OUT/statements.log" >&2
  exit 1
fi
echo "GATE_2B_STATEMENT_FIDELITY: PASS" | tee -a "$OUT/summary.log"
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" DumpEnvInventory.lean) > "$OUT/env_inventory.json" 2> "$OUT/env_inventory.err"
if [ -s "$OUT/env_inventory.err" ]; then
  echo "ERROR: DumpEnvInventory.lean produced unexpected stderr:" >&2
  cat "$OUT/env_inventory.err" >&2
  exit 1
fi
echo "GATE_2C_COMPILED_ENV_INVENTORY: PASS" | tee -a "$OUT/summary.log"
if [ -n "$EXPORT_CONSTANTS_PATH" ]; then
  (cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" PrintConstants.lean) > "$EXPORT_CONSTANTS_PATH"
  echo "LEAN_CONSTANTS_EXPORTED: $EXPORT_CONSTANTS_PATH" | tee -a "$OUT/summary.log"
fi

echo "=== [3/5] Run 2 — Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v KStrongThresholdCert) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

THM_TARGETS=(
  KStrongThresholdCert.exact_k_strong_orientation_threshold
  KStrongThresholdCert.exact_sharp_threshold_dichotomy
  KStrongThresholdCert.sharpness_counterexample
  KStrongThresholdCert.sharpness_endpoint
  KStrongThresholdCert.sharpness_counterexample_full
  KStrongThresholdCert.regime1_existence
  KStrongThresholdCert.regime2_existence
  KStrongThresholdCert.partition_lemma
  KStrongThresholdCert.hakimi_orientation
  KStrongThresholdCert.hakimi_cluster_repair
  KStrongThresholdCert.chooseCrossSigns_spec
  KStrongThresholdCert.exists_vertex_targets_on_cluster
  KStrongThresholdCert.hard_lemma_b_slack
  KStrongThresholdCert.hard_lemma_b_witness
  KStrongThresholdCert.hard_lemma_b_code_exists
  KStrongThresholdCert.enlarge_separating_cut
  KStrongThresholdCert.exists_separating_cut
  KStrongThresholdCert.cut_size_lower_bound
  KStrongThresholdCert.cut_concavity
  KStrongThresholdCert.balanced_outDeg_ge
  KStrongThresholdCert.balanced_inDeg_ge
  KStrongThresholdCert.min_deg_rules_out_small_1_2
  KStrongThresholdCert.small_side_disagreements_A
  KStrongThresholdCert.small_side_disagreements
  KStrongThresholdCert.central_binom_lower
  KStrongThresholdCert.eventH_count_lower
  KStrongThresholdCert.universal_block_mgf
  KStrongThresholdCert.mgf_signed_block
  KStrongThresholdCert.mgf_reservoir_bound
  KStrongThresholdCert.frozen_cut_bound
  KStrongThresholdCert.mgf_disagree_pairs_bound
  KStrongThresholdCert.completeOrient_isOrientation
  KStrongThresholdCert.completeOrient_isBalanced
  KStrongThresholdCert.sum_delta1_cluster_zero
  KStrongThresholdCert.sum_deltaCross_cluster_of_eventH
  KStrongThresholdCert.reg2_frozen_cut_bound
  KStrongThresholdCert.reg2_pair_disagree_bound
  KStrongThresholdCert.frozen_disagreements_le_complete
  KStrongThresholdCert.reg2_hakimi_set_tails
  KStrongThresholdCert.outDeg_rev
  KStrongThresholdCert.inDeg_rev
  KStrongThresholdCert.findEdgeIdx_none_of_not_adj
  KStrongThresholdCert.edgeListG_length_le
  KStrongThresholdCert.sumProd_mul_right
)
DEF_TARGETS=(
  KStrongThresholdCert.frozenEdgeSign
)

echo "=== Exporting complete library closure via leanexport & checking compiled-env bijection ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" KStrongThresholdCert -- "${THM_TARGETS[@]}" "${DEF_TARGETS[@]}") > "$TMP_WORK/kstrong_threshold.ndjson"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_ndjson_export.py" \
  "$TMP_WORK/kstrong_threshold.ndjson" \
  --def-target "${DEF_TARGETS[0]}" \
  --env-inventory "$OUT/env_inventory.json" \
  "${THM_TARGETS[@]}" | tee "$OUT/ndjson_check.log"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin) ==="
cat > "$TMP_WORK/nanoda.json" <<JSONEOF
{
  "export_file_path": "$TMP_WORK/kstrong_threshold.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
"$TOOLCHAIN/nanoda_bin" "$TMP_WORK/nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log" || { echo "ERROR: nanoda_bin did not report zero errors" >&2; exit 1; }
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified) ==="
"$TOOLCHAIN/con-ron" --verified --jobs=2 "$TMP_WORK/kstrong_threshold.ndjson" 2>&1 | tee "$OUT/con_ron.log"
grep -q "accepted .* declarations (--verified)" "$OUT/con_ron.log" || { echo "ERROR: con-ron --verified did not accept declarations" >&2; exit 1; }
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

check_kernel_counts "$OUT/ndjson_check.log" "$OUT/nanoda.log" "$OUT/con_ron.log"

rm -f "$TMP_WORK/kstrong_threshold.ndjson"

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
cmp -s "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256" || { echo "ERROR: Lean source tree was mutated during verification!" >&2; exit 1; }
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ==="

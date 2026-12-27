#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Adversarial tamper, manifest security, statement-fidelity, and deep text/PDF hygiene suite (140 controls).

Runs cleanly under BOTH `python3 -O -B` and `python3 -B` (zero bare `assert`, zero floats).
Enforces ZERO self-exemption and fail-closed file coverage: every regular file in the bundle
is scanned (including this script itself), unrecognized extensions are rejected, and any Python
bytecode cache or file is forbidden.
Includes:
  - Case-insensitive, underscore-bounded, NFKC/NFD Unicode format (`Cf`) & combining (`Mn`/`Mc`/`Me`)
    stripped, Cyrillic/Greek confusable-mapped, de-hyphenated, and multi-separator normalized scanning.
  - Pure-stdlib PDF `/ObjStm` + `/ToUnicode` CMap prose extraction with `#XX` name unescaping and
    comment stripping prior to dictionary key matching, two-pass indirect `/Length`/`/Filter`/
    `/DecodeParms` resolution, complete stream decoding (`FlateDecode`, `ASCIIHexDecode`, `ASCII85Decode`),
    and explicit rejection of unsupported filters, `/Encrypt`, external `/F` streams, `/Predictor > 1`,
    empty/malformed `/ObjStm`, duplicate object numbers, leftover compressed bytes, and post-`%%EOF` payloads.
  - UTF-16BE/LE metadata, percent-decoded `/URI`, `/Outlines`, `/ActualText` inline dicts, PDF comments,
    and hex-unescaped PDF name object scanning, plus mandatory positive prose anchors and 2-byte CID
    glyph-ID negative controls.
  - Explicit expected control roster asserted for exact set equality, uniqueness, and exact totals.
"""

import argparse
import base64
import hashlib
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unicodedata
import urllib.parse
import zlib


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


# Structural hygiene regexes built without literal forbidden substrings so this
# script passes its own zero-self-exemption normalized hygiene scan.
# Uses non-alphanumeric boundaries so `_` acts as a word boundary, and re.IGNORECASE.
_NB_L = r"(?<![A-Za-z0-9])"
_NB_R = r"(?![A-Za-z0-9])"
_SEP_RUN = r"[-_ \t./\\|~·•\u2010-\u2015]*"
_CONFUSABLE_TRANS = str.maketrans({
    # Common Cyrillic Latin-confusables
    "\u0410": "A", "\u0430": "a",
    "\u0412": "B",
    "\u0421": "C", "\u0441": "c",
    "\u0415": "E", "\u0435": "e",
    "\u041d": "H",
    "\u0406": "I", "\u0456": "i",
    "\u0408": "J", "\u0458": "j",
    "\u041a": "K", "\u043a": "k",
    "\u041c": "M",
    "\u041e": "O", "\u043e": "o",
    "\u0420": "P", "\u0440": "p",
    "\u0405": "S", "\u0455": "s",
    "\u0422": "T",
    "\u0425": "X", "\u0445": "x",
    "\u0423": "Y", "\u0443": "y",
    "\u0500": "D", "\u0501": "d",
    # Common Greek Latin-confusables
    "\u0391": "A",
    "\u0392": "B",
    "\u0395": "E",
    "\u0396": "Z",
    "\u0397": "H",
    "\u0399": "I",
    "\u039a": "K",
    "\u039c": "M",
    "\u039d": "N",
    "\u039f": "O", "\u03bf": "o",
    "\u03a1": "P", "\u03c1": "p",
    "\u03a4": "T", "\u03c4": "t",
    "\u03a5": "Y",
    "\u03a7": "X", "\u03c7": "x",
})
STRUCTURAL_PATTERNS = [
    ("abs_user_path_mac", re.compile("/" + "Users/", re.IGNORECASE)),
    ("abs_user_path_linux", re.compile("/" + "home/", re.IGNORECASE)),
    ("abs_tmp_path", re.compile("/" + "tmp/", re.IGNORECASE)),
    ("internal_track_id", re.compile(_NB_L + chr(68) + _SEP_RUN + chr(75) + _SEP_RUN + r"\d+" + _NB_R, re.IGNORECASE)),
    ("internal_wave_id", re.compile(_NB_L + chr(87) + "ave" + _SEP_RUN + r"\d+" + _NB_R, re.IGNORECASE)),
    ("internal_rc_id", re.compile(_NB_L + chr(82) + _SEP_RUN + chr(67) + _SEP_RUN + r"\d+" + _NB_R, re.IGNORECASE)),
    ("deferred_task_marker", re.compile(_NB_L + chr(84) + "O" + "DO" + _NB_R, re.IGNORECASE)),
    ("defect_fix_marker", re.compile(_NB_L + chr(70) + "IX" + "ME" + _NB_R, re.IGNORECASE)),
    ("placeholder_marker", re.compile("__" + "PLACE" + "HOLDER" + "__", re.IGNORECASE)),
    (
        "review_label_marker",
        re.compile(
            _NB_L + r"(?:" + chr(66) + "LOCK" + "ER" + "|" + chr(77) + "AJ" + "OR" + "|" + chr(77) + "IN" + "OR" + r")" + _SEP_RUN + r"\d+" + _NB_R,
            re.IGNORECASE,
        ),
    ),
]

# SHA-256 digests of lowercased internal host/track/tool words
# (stored strictly as digests so zero plaintext internal identifiers exist here).
FORBIDDEN_WORD_HASHES = frozenset({
    "b4210ac5d2f7533329d7c9cc9de402c5bfe65375384582bc52e9ea0e487fe42c",
    "b41561cf03183c9187b6f1351b452fc7cd335f48380664f405e2686cd02d6f3e",
    "1f29f2d29f02f2608eb72d45625ba3a851eda1ee2be1bda22427a584b787c722",
    "d2dae6d1b4625413eade8cafcb06d6d000fdb57d963fc3c5c497084d42288319",
    "57f1209fca1b3f35be2e53ee009a0694017caebade7e223396207188f5cb1a90",
    "e58cf1d062cfa1781b268db297215a4ae687e0da8db55811f0d01376cbd12eb5",
    "62f8e1ec095e1857446d403d1431007de8813aea9553a56ccd4552a131b1f297",
    "6f7ac1823da81d2e52d1a1549ee69c85bbf8bb56d06682849e7c09da2785ce3b",
    "693b286515bd1dd00865e7b60e4e53556537bbe4b1cc90ab608d94eb7c56fdc6",
    "e12ce8285efc67c6d93d3a122e2589ed95089bcbb775ba5634d94e2b8385db07",
    "ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32",
    "c857d09db23e6822e3600bc06ad8d58f92ed62bc8efd81c753f77048662cb97d",
    "57de4cf40144bdf7d00010f2f5557a7d642c2b9705309bfade167dd313e2ca93",
    "0d285048800bddf6c05bbdd404f9d10eacc6ebe15b28a6f4d68eb8e7fc21942e",
    "0d8b8fc16185102d2740178f6203ea29927eaf7008d6adfeca0f05256c8fb272",
    "4aeff8cc707842346e68bcc28bcedd8c681eb3a834657a0e4f28ea4e33ee6bb1",
    "b9ddab192412f55739979887c6b66577aa022ac98791d205f2ccfd9644b21e82",
})

WORD_RE_FULL = re.compile(r"[A-Za-z0-9_]+")
WORD_RE_ALNUM = re.compile(r"[A-Za-z0-9]+")

BASELINE_CONSTANTS = {
    "n0_threshold": 1_000_000_000,
    "K_part": 3000,
    "C_reg1": 8,
    "Lambda_reg1": 2,
    "R_reg1": 23,
    "C_reg2": 13,
    "Lambda_reg2": 4,
    "R_reg2": 44,
    "T_disagree": 48,
}

EXPECTED_45_DECLS = [
    "KStrongThresholdCert.exact_k_strong_orientation_threshold",
    "KStrongThresholdCert.exact_sharp_threshold_dichotomy",
    "KStrongThresholdCert.sharpness_counterexample",
    "KStrongThresholdCert.sharpness_endpoint",
    "KStrongThresholdCert.sharpness_counterexample_full",
    "KStrongThresholdCert.regime1_existence",
    "KStrongThresholdCert.regime2_existence",
    "KStrongThresholdCert.partition_lemma",
    "KStrongThresholdCert.hakimi_orientation",
    "KStrongThresholdCert.hakimi_cluster_repair",
    "KStrongThresholdCert.chooseCrossSigns_spec",
    "KStrongThresholdCert.exists_vertex_targets_on_cluster",
    "KStrongThresholdCert.hard_lemma_b_slack",
    "KStrongThresholdCert.hard_lemma_b_witness",
    "KStrongThresholdCert.hard_lemma_b_code_exists",
    "KStrongThresholdCert.enlarge_separating_cut",
    "KStrongThresholdCert.exists_separating_cut",
    "KStrongThresholdCert.cut_size_lower_bound",
    "KStrongThresholdCert.cut_concavity",
    "KStrongThresholdCert.balanced_outDeg_ge",
    "KStrongThresholdCert.balanced_inDeg_ge",
    "KStrongThresholdCert.min_deg_rules_out_small_1_2",
    "KStrongThresholdCert.small_side_disagreements_A",
    "KStrongThresholdCert.small_side_disagreements",
    "KStrongThresholdCert.central_binom_lower",
    "KStrongThresholdCert.eventH_count_lower",
    "KStrongThresholdCert.universal_block_mgf",
    "KStrongThresholdCert.mgf_signed_block",
    "KStrongThresholdCert.mgf_reservoir_bound",
    "KStrongThresholdCert.frozen_cut_bound",
    "KStrongThresholdCert.mgf_disagree_pairs_bound",
    "KStrongThresholdCert.completeOrient_isOrientation",
    "KStrongThresholdCert.completeOrient_isBalanced",
    "KStrongThresholdCert.sum_delta1_cluster_zero",
    "KStrongThresholdCert.sum_deltaCross_cluster_of_eventH",
    "KStrongThresholdCert.reg2_frozen_cut_bound",
    "KStrongThresholdCert.reg2_pair_disagree_bound",
    "KStrongThresholdCert.frozen_disagreements_le_complete",
    "KStrongThresholdCert.reg2_hakimi_set_tails",
    "KStrongThresholdCert.outDeg_rev",
    "KStrongThresholdCert.inDeg_rev",
    "KStrongThresholdCert.findEdgeIdx_none_of_not_adj",
    "KStrongThresholdCert.edgeListG_length_le",
    "KStrongThresholdCert.sumProd_mul_right",
    "KStrongThresholdCert.frozenEdgeSign",
]

ALLOWED_TEXT_EXTS = frozenset({
    ".lean", ".py", ".cpp", ".sh", ".tex", ".md", ".cff", ".toml", ".json", ".txt", ".sha256",
})
ALLOWED_EXTENSIONLESS_FILES = frozenset({"LICENSE", "lean-toolchain"})

# Authoritative expected control roster (140 controls: 15 positive, 125 negative).
# Both tamper_suite.py and verify_all.sh enforce exact set equality and totals against this roster.
EXPECTED_CONTROLS: list[tuple[str, str]] = [
    # Group A: Dual Independent Zero-Float Verifiers (43 controls: 5 positive, 38 negative)
    ("cpp_o3_valid", "positive"),
    ("cpp_san_valid", "positive"),
    ("cpp_o3_eq_san", "positive"),
    ("py_valid", "positive"),
    ("cross_verifier_parity", "positive"),
    ("cpp_rejects_mut_n0_threshold", "negative"),
    ("py_rejects_mut_n0_threshold", "negative"),
    ("cpp_rejects_mut_K_part", "negative"),
    ("py_rejects_mut_K_part", "negative"),
    ("cpp_rejects_mut_C_reg1", "negative"),
    ("py_rejects_mut_C_reg1", "negative"),
    ("cpp_rejects_mut_Lambda_reg1", "negative"),
    ("py_rejects_mut_Lambda_reg1", "negative"),
    ("cpp_rejects_mut_R_reg1", "negative"),
    ("py_rejects_mut_R_reg1", "negative"),
    ("cpp_rejects_mut_C_reg2", "negative"),
    ("py_rejects_mut_C_reg2", "negative"),
    ("cpp_rejects_mut_Lambda_reg2", "negative"),
    ("py_rejects_mut_Lambda_reg2", "negative"),
    ("cpp_rejects_mut_R_reg2", "negative"),
    ("py_rejects_mut_R_reg2", "negative"),
    ("cpp_rejects_mut_T_disagree", "negative"),
    ("py_rejects_mut_T_disagree", "negative"),
    ("cpp_rejects_missing_key", "negative"),
    ("py_rejects_missing_key", "negative"),
    ("cpp_rejects_duplicate_key", "negative"),
    ("py_rejects_duplicate_key", "negative"),
    ("cpp_rejects_float_value", "negative"),
    ("py_rejects_float_value", "negative"),
    ("cpp_rejects_malformed_line", "negative"),
    ("py_rejects_malformed_line", "negative"),
    ("cpp_rejects_missing_constants", "negative"),
    ("py_rejects_missing_constants", "negative"),
    ("cpp_rejects_empty_constants_arg", "negative"),
    ("py_rejects_empty_constants_arg", "negative"),
    ("cpp_rejects_unicode_digits", "negative"),
    ("py_rejects_unicode_digits", "negative"),
    ("cpp_self_test_mode_rejected_by_receipt_gate", "negative"),
    ("py_self_test_mode_rejected_by_receipt_gate", "negative"),
    ("cpp_rejects_nbsp_u2028_vtab", "negative"),
    ("py_rejects_nbsp_u2028_vtab", "negative"),
    ("cpp_hakimi_rejects_suppressed_matrix_update", "negative"),
    ("py_hakimi_rejects_suppressed_matrix_update", "negative"),
    # Group B: check_axioms_output.py strict parser controls (13 controls: 1 positive, 12 negative)
    ("axioms_valid_45_decls", "positive"),
    ("axioms_rejects_missing_decl", "negative"),
    ("axioms_rejects_extra_decl", "negative"),
    ("axioms_rejects_duplicate_decl", "negative"),
    ("axioms_rejects_custom_axiom", "negative"),
    ("axioms_rejects_sorryAx", "negative"),
    ("axioms_rejects_empty_brackets", "negative"),
    ("axioms_rejects_empty_comma_entry", "negative"),
    ("axioms_rejects_cr_byte", "negative"),
    ("axioms_rejects_unicode_line_sep", "negative"),
    ("axioms_rejects_missing_final_lf", "negative"),
    ("axioms_rejects_ascii_control_char", "negative"),
    ("axioms_rejects_tab_whitespace", "negative"),
    # Group C: check_ndjson_export.py structural & compiled-env bijection controls (9 controls: 1 positive, 8 negative)
    ("ndjson_valid_minimal", "positive"),
    ("ndjson_rejects_missing_target", "negative"),
    ("ndjson_rejects_missing_def_target", "negative"),
    ("ndjson_rejects_unpermitted_axiom", "negative"),
    ("ndjson_rejects_bad_schema_key", "negative"),
    ("ndjson_rejects_unresolved_ref", "negative"),
    ("ndjson_rejects_missing_meta", "negative"),
    ("ndjson_rejects_unused_umbrella_theorem", "negative"),
    ("ndjson_rejects_env_kind_mismatch", "negative"),
    # Group D: verify_lean.sh kernel-count & library hygiene controls (16 controls: 1 positive, 15 negative)
    ("kernel_counts_valid", "positive"),
    ("kernel_counts_rejects_nanoda_mismatch", "negative"),
    ("kernel_counts_rejects_con_ron_mismatch", "negative"),
    ("kernel_counts_rejects_decomp_mismatch", "negative"),
    ("kernel_counts_rejects_parse_error", "negative"),
    ("kernel_counts_rejects_duplicate_nanoda_records", "negative"),
    ("kernel_counts_rejects_duplicate_con_ron_records", "negative"),
    ("kernel_counts_rejects_zero_counts", "negative"),
    ("kernel_counts_rejects_wrong_exact_total", "negative"),
    ("lean_hygiene_rejects_macro_rules", "negative"),
    ("lean_hygiene_rejects_line_comment_hidden_instance", "negative"),
    ("lean_hygiene_rejects_import_lean_run_meta", "negative"),
    ("lean_hygiene_rejects_guillemet_identifier", "negative"),
    ("lean_hygiene_rejects_set_option_and_sorryax", "negative"),
    ("lean_hygiene_rejects_raw_string_literal", "negative"),
    ("lean_hygiene_rejects_interp_nested_string_sorry", "negative"),
    # Group D2: Lean CheckStatements.lean statement-fidelity controls (10 controls: 1 positive, 9 negative)
    ("statement_fidelity_accepts_exact_stub", "positive"),
    ("statement_fidelity_rejects_weakened_5k_bound", "negative"),
    ("statement_fidelity_rejects_dropped_symmetry", "negative"),
    ("statement_fidelity_rejects_weakened_n0", "negative"),
    ("statement_fidelity_rejects_digon_only_outdeg", "negative"),
    ("statement_fidelity_rejects_trivial_reach_ctor", "negative"),
    ("statement_fidelity_rejects_extra_digraph_field", "negative"),
    ("statement_fidelity_rejects_shadowed_le_nat", "negative"),
    ("statement_fidelity_rejects_namespace_shadowing", "negative"),
    ("statement_fidelity_rejects_ofnat_3_override", "negative"),
    # Group E: verify_all.sh --check-manifest-only & roster controls (17 controls: 3 positive, 14 negative)
    ("manifest_valid_clean_copy", "positive"),
    ("manifest_valid_with_git_dir", "positive"),
    ("manifest_valid_group_writable_0664_0775", "positive"),
    ("manifest_rejects_tampered_file", "negative"),
    ("manifest_rejects_missing_file", "negative"),
    ("manifest_rejects_extra_unlisted_file", "negative"),
    ("manifest_rejects_unexpected_empty_dir", "negative"),
    ("manifest_rejects_world_writable_mode", "negative"),
    ("manifest_rejects_symlink", "negative"),
    ("manifest_rejects_git_symlink", "negative"),
    ("manifest_rejects_crlf_manifest", "negative"),
    ("manifest_rejects_bad_anchor_sha", "negative"),
    ("manifest_rejects_malformed_anchor_sha", "negative"),
    ("manifest_rejects_pycache_dir", "negative"),
    ("manifest_rejects_pyc_file", "negative"),
    ("verify_all_rejects_dummy_tamper_roster", "negative"),
    ("verify_all_rejects_duplicated_same_mode_tamper_reports", "negative"),
    # Group F: Deep Fail-Closed Text & Hardened PDF Hygiene Controls (32 controls: 3 positive, 29 negative)
    ("hygiene_all_files_fail_closed_zero_self_exemption", "positive"),
    ("hygiene_rejects_pycache_notes_and_pyc", "negative"),
    ("hygiene_rejects_unrecognized_ext_yml", "negative"),
    ("hygiene_rejects_synthetic_plaintext_leak", "negative"),
    ("hygiene_rejects_synthetic_review_label", "negative"),
    ("hygiene_rejects_case_insensitive_underscore_token", "negative"),
    ("hygiene_rejects_despaced_source_token", "negative"),
    ("hygiene_rejects_leaked_filename_and_dirname", "negative"),
    ("hygiene_rejects_nfkc_zerowidth_and_separator_split_token", "negative"),
    ("hygiene_rejects_unicode_cf_combining_confusable_and_multiseps", "negative"),
    ("hygiene_pdf_tounicode_prose_anchors", "positive"),
    ("hygiene_pdf_tounicode_clean", "positive"),
    ("hygiene_pdf_rejects_cid_tounicode_forbidden_token", "negative"),
    ("hygiene_pdf_rejects_kerned_tj_forbidden_token", "negative"),
    ("hygiene_pdf_rejects_utf16be_title_token", "negative"),
    ("hygiene_pdf_rejects_uri_and_keywords_token", "negative"),
    ("hygiene_pdf_rejects_percent_encoded_uri_token", "negative"),
    ("hygiene_pdf_rejects_outline_bookmark_token", "negative"),
    ("hygiene_pdf_rejects_hyphenated_linebreak_token", "negative"),
    ("hygiene_pdf_rejects_actualtext_token", "negative"),
    ("hygiene_pdf_rejects_comment_token", "negative"),
    ("hygiene_pdf_rejects_asciihex_stream_token", "negative"),
    ("hygiene_pdf_rejects_unsupported_filter", "negative"),
    ("hygiene_pdf_rejects_encrypt", "negative"),
    ("hygiene_pdf_rejects_external_stream_f", "negative"),
    ("hygiene_pdf_rejects_predictor_gt_1", "negative"),
    ("hygiene_pdf_rejects_malformed_objstm", "negative"),
    ("hygiene_pdf_rejects_indirect_length_stream_token", "negative"),
    ("hygiene_pdf_rejects_hex_escaped_keys", "negative"),
    ("hygiene_pdf_rejects_unresolved_filter_array_entry", "negative"),
    ("hygiene_pdf_rejects_empty_objstm", "negative"),
    ("hygiene_pdf_rejects_trailing_eof_dup_obj_and_leftover_flate", "negative"),
]


def _scan_raw_text_once(text: str, label: str) -> list[str]:
    hits = []
    for name, pat in STRUCTURAL_PATTERNS:
        m = pat.search(text)
        if m:
            hits.append(f"{label}: structural match {name} ({m.group(0)!r})")
    checked_words: set[str] = set()
    for regex in (WORD_RE_FULL, WORD_RE_ALNUM):
        for m in regex.finditer(text):
            w = m.group(0).lower()
            if w in checked_words:
                continue
            checked_words.add(w)
            h = hashlib.sha256(w.encode("utf-8")).hexdigest()
            if h in FORBIDDEN_WORD_HASHES:
                hits.append(f"{label}: hashed internal identifier match (sha256={h[:12]})")
    return hits


def _normalize_text_for_hygiene(text: str) -> str:
    """NFKC + NFD normalize, strip ALL Unicode Cf/Mn/Mc/Me chars, map Cyrillic/Greek confusables."""
    decomposed = unicodedata.normalize("NFD", unicodedata.normalize("NFKC", text))
    stripped = "".join(
        ch for ch in decomposed
        if unicodedata.category(ch) not in ("Cf", "Mn", "Mc", "Me")
    )
    return unicodedata.normalize("NFKC", stripped.translate(_CONFUSABLE_TRANS))


def scan_text_hygiene(text: str, label: str, include_line_collapsed: bool = False) -> list[str]:
    """Scan raw, Unicode-normalized (NFKC/NFD, Cf/Mn/Mc/Me stripped, confusables mapped), de-hyphenated, and separator-collapsed text."""
    hits: list[str] = []
    seen: set[str] = set()

    def add_hits(items: list[str]) -> None:
        for item in items:
            if item not in seen:
                seen.add(item)
                hits.append(item)

    add_hits(_scan_raw_text_once(text, label))
    norm = _normalize_text_for_hygiene(text)
    if norm != text:
        add_hits(_scan_raw_text_once(norm, f"{label}[norm]"))
    # Join hyphenated line breaks and hyphen-space splits
    dehyph_nl = re.sub(r"[-\u00ad\u2010][ \t]*\r?\n[ \t]*", "", norm)
    if dehyph_nl != norm:
        add_hits(_scan_raw_text_once(dehyph_nl, f"{label}[dehyph-nl]"))
    dehyph_sp = re.sub(r"([A-Za-z0-9])[-\u00ad\u2010][ \t]+([A-Za-z0-9])", r"\1\2", dehyph_nl)
    if dehyph_sp != dehyph_nl:
        add_hits(_scan_raw_text_once(dehyph_sp, f"{label}[dehyph-sp]"))
    # Join single-character spaced/separator-split runs (e.g. "A B 1 2", "A--B__1..2", "A/B/1/2")
    dekerned = re.sub(
        r"(?<![A-Za-z0-9])((?:[A-Za-z0-9][-_ \t./\\|~·•\u2010-\u2015]+){2,}[A-Za-z0-9])(?![A-Za-z0-9])",
        lambda m: re.sub(r"[-_ \t./\\|~·•\u2010-\u2015]+", "", m.group(1)),
        dehyph_sp,
    )
    if dekerned != dehyph_sp:
        add_hits(_scan_raw_text_once(dekerned, f"{label}[dekerned]"))
    if include_line_collapsed:
        line_collapsed = "\n".join(re.sub(r"[ \t]+", "", ln) for ln in dehyph_sp.splitlines())
        if line_collapsed != dehyph_sp:
            add_hits(_scan_raw_text_once(line_collapsed, f"{label}[collapsed]"))
    return hits


def scan_pdf_text_hygiene(text: str, label: str) -> list[str]:
    """Scan raw, de-hyphenated, de-kerned, and line-collapsed PDF prose for leaks."""
    return scan_text_hygiene(text, label, include_line_collapsed=True)


def _unescape_pdf_name_bytes(raw_name: bytes) -> str:
    """Decode PDF #XX hex escapes inside a PDF name object."""
    def repl(m: re.Match) -> bytes:
        return bytes([int(m.group(1), 16)])
    unesc = re.sub(rb"#([0-9A-Fa-f]{2})", repl, raw_name)
    try:
        return unesc.decode("utf-8")
    except UnicodeDecodeError:
        return unesc.decode("latin-1", errors="replace")


def _unescape_pdf_literal_bytes(raw: bytes) -> bytes:
    out = bytearray()
    i = 0
    n = len(raw)
    while i < n:
        b = raw[i]
        if b == 92 and i + 1 < n:  # backslash
            nxt = raw[i + 1]
            if nxt == ord("n"):
                out.append(10); i += 2
            elif nxt == ord("r"):
                out.append(13); i += 2
            elif nxt == ord("t"):
                out.append(9); i += 2
            elif nxt == ord("b"):
                out.append(8); i += 2
            elif nxt == ord("f"):
                out.append(12); i += 2
            elif nxt in (ord("("), ord(")"), 92):
                out.append(nxt); i += 2
            elif nxt == 13:
                i += 3 if (i + 2 < n and raw[i + 2] == 10) else 2
            elif nxt == 10:
                i += 2
            elif 48 <= nxt <= 55:
                j = i + 1
                oct_digits = []
                while j < n and len(oct_digits) < 3 and 48 <= raw[j] <= 55:
                    oct_digits.append(chr(raw[j]))
                    j += 1
                out.append(int("".join(oct_digits), 8) & 0xFF)
                i = j
            else:
                out.append(nxt); i += 2
        else:
            out.append(b)
            i += 1
    return bytes(out)


_PDF_DELIM_OR_WS = frozenset(b" \t\r\n\f\x00/<>[]()%")
_PDF_HEX_BYTES = frozenset(b"0123456789abcdefABCDEF")


def _normalize_pdf_dict_for_parsing(data: bytes) -> bytes:
    """Strip PDF comments outside strings and decode #XX hex escapes in PDF /Name tokens before structural parsing."""
    out = bytearray()
    i = 0
    n = len(data)
    while i < n:
        c = data[i]
        if c == ord("("):
            # Copy literal string verbatim (respecting backslash escapes and nested parens)
            out.append(c)
            i += 1
            depth = 1
            while i < n and depth > 0:
                ch = data[i]
                if ch == 92 and i + 1 < n:
                    out.append(ch)
                    out.append(data[i + 1])
                    i += 2
                elif ch == ord("("):
                    depth += 1
                    out.append(ch)
                    i += 1
                elif ch == ord(")"):
                    depth -= 1
                    out.append(ch)
                    i += 1
                else:
                    out.append(ch)
                    i += 1
            continue
        if c == ord("<") and i + 1 < n and data[i + 1] == ord("<"):
            out.extend(b"<<")
            i += 2
            continue
        if c == ord(">") and i + 1 < n and data[i + 1] == ord(">"):
            out.extend(b">>")
            i += 2
            continue
        if c == ord("<"):
            j = data.find(b">", i + 1)
            if j == -1:
                out.extend(data[i:])
                break
            out.extend(data[i:j + 1])
            i = j + 1
            continue
        if c == ord("%"):
            while i < n and data[i] not in (10, 13):
                i += 1
            out.append(32)
            continue
        if c == ord("/"):
            out.append(c)
            i += 1
            while i < n and data[i] not in _PDF_DELIM_OR_WS:
                if data[i] == ord("#"):
                    if i + 2 >= n or data[i + 1] not in _PDF_HEX_BYTES or data[i + 2] not in _PDF_HEX_BYTES:
                        raise RuntimeError("Malformed PDF #XX name escape (fail-closed)")
                    val = int(data[i + 1:i + 3], 16)
                    if val == 0:
                        raise RuntimeError("Null #00 escape in PDF name object (fail-closed)")
                    if 0x21 <= val <= 0x7E and val not in b"/<>[]()%#":
                        out.append(val)
                    else:
                        out.extend(data[i:i + 3])
                    i += 3
                else:
                    out.append(data[i])
                    i += 1
            continue
        out.append(c)
        i += 1
    return bytes(out)


def _resolve_pdf_filters(norm_dict: bytes, non_stream_norm_objs: dict[int, bytes]) -> list[str]:
    """Resolve direct or indirect /Filter entries (single name or array of names/indirect refs); fail closed on unresolved/invalid entries."""
    m_key = re.search(rb"/Filter(?![A-Za-z0-9_#])", norm_dict)
    if not m_key:
        return []

    def parse_single_name_obj(obj_bytes: bytes, label: str) -> str:
        s = obj_bytes.strip()
        m_nm = re.fullmatch(rb"/([^\s/<>\[\]()%]+)", s)
        if not m_nm:
            raise RuntimeError(f"Unparseable PDF /Filter name {label} (fail-closed)")
        return _unescape_pdf_name_bytes(m_nm.group(1))

    def parse_filter_array(arr_body: bytes) -> list[str]:
        filters_out: list[str] = []
        pos_a = 0
        na = len(arr_body)
        while pos_a < na:
            while pos_a < na and arr_body[pos_a] in b" \t\r\n\f\x00":
                pos_a += 1
            if pos_a >= na:
                break
            if arr_body[pos_a] == ord("/"):
                end_a = pos_a + 1
                while end_a < na and arr_body[end_a] not in _PDF_DELIM_OR_WS:
                    end_a += 1
                if end_a == pos_a + 1:
                    raise RuntimeError("Empty name in PDF /Filter array (fail-closed)")
                filters_out.append(_unescape_pdf_name_bytes(arr_body[pos_a + 1:end_a]))
                pos_a = end_a
                continue
            m_ref = re.match(rb"(\d+)\s+(\d+)\s+R(?=$|[\s/<>\[\]()%])", arr_body[pos_a:])
            if m_ref:
                ref_id = int(m_ref.group(1))
                ref_body = non_stream_norm_objs.get(ref_id)
                if ref_body is None:
                    raise RuntimeError(f"Unresolved indirect entry {ref_id} 0 R in PDF /Filter array (fail-closed)")
                filters_out.append(parse_single_name_obj(ref_body, f"ref {ref_id}"))
                pos_a += m_ref.end()
                continue
            raise RuntimeError(f"Unresolved or invalid entry in PDF /Filter array at {arr_body[pos_a:pos_a + 24]!r} (fail-closed)")
        return filters_out

    rest = norm_dict[m_key.end():].lstrip(b" \t\r\n\f\x00")
    if rest.startswith(b"/"):
        m_one = re.match(rb"/([^\s/<>\[\]()%]+)", rest)
        if not m_one:
            raise RuntimeError("Unparseable direct PDF /Filter name (fail-closed)")
        return [_unescape_pdf_name_bytes(m_one.group(1))]
    if rest.startswith(b"["):
        close_idx = rest.find(b"]", 1)
        if close_idx == -1:
            raise RuntimeError("Unterminated PDF /Filter array (fail-closed)")
        return parse_filter_array(rest[1:close_idx])
    m_iref = re.match(rb"(\d+)\s+(\d+)\s+R(?=$|[\s/<>\[\]()%])", rest)
    if m_iref:
        ref_id = int(m_iref.group(1))
        ref_body = non_stream_norm_objs.get(ref_id)
        if ref_body is None:
            raise RuntimeError(f"Unresolved indirect PDF /Filter reference {ref_id} 0 R (fail-closed)")
        rb_s = ref_body.strip()
        if rb_s.startswith(b"[") and rb_s.endswith(b"]"):
            return parse_filter_array(rb_s[1:-1])
        return [parse_single_name_obj(rb_s, f"ref {ref_id}")]
    raise RuntimeError("PDF stream has unparseable /Filter entry (fail-closed)")


def _decode_ascii_hex_stream(data: bytes) -> bytes:
    eod = data.find(b">")
    if eod != -1:
        if data[eod + 1:].strip(b" \t\r\n\f\x00"):
            raise RuntimeError("Unconsumed trailing data after PDF /ASCIIHexDecode EOD marker (fail-closed)")
        body = data[:eod]
    else:
        body = data
    cleaned = re.sub(rb"[\x00\t\n\f\r ]+", b"", body)
    if len(cleaned) % 2 == 1:
        cleaned += b"0"
    if not re.fullmatch(rb"[0-9A-Fa-f]*", cleaned):
        raise RuntimeError("Invalid hex payload in PDF /ASCIIHexDecode stream")
    return bytes.fromhex(cleaned.decode("ascii"))


def _decode_ascii85_stream(data: bytes) -> bytes:
    eod = data.find(b"~>")
    if eod != -1:
        if data[eod + 2:].strip(b" \t\r\n\f\x00"):
            raise RuntimeError("Unconsumed trailing data after PDF /ASCII85Decode EOD marker (fail-closed)")
        body = data[:eod]
    else:
        body = data
    try:
        return base64.a85decode(body, adobe=False, ignorechars=b" \t\r\n\f\x00")
    except ValueError as exc:
        raise RuntimeError(f"Invalid payload in PDF /ASCII85Decode stream: {exc}") from exc


def _decode_flate_stream(data: bytes) -> bytes:
    last_err = "unknown zlib error"
    for wbits in (zlib.MAX_WBITS, -zlib.MAX_WBITS):
        try:
            decomp = zlib.decompressobj(wbits)
            out = decomp.decompress(data) + decomp.flush()
            if not decomp.eof:
                last_err = "truncated Flate stream (EOF not reached)"
                continue
            if decomp.unused_data.strip(b" \t\r\n"):
                raise RuntimeError(
                    f"Unconsumed trailing compressed data ({len(decomp.unused_data)} bytes) in PDF /FlateDecode stream (fail-closed)"
                )
            return out
        except zlib.error as exc:
            last_err = str(exc)
    raise RuntimeError(f"Failed to decompress PDF /FlateDecode stream (fail-closed): {last_err}")


def _check_pdf_predictor_fail_closed(norm_bytes: bytes, non_stream_norm_objs: dict[int, bytes]) -> None:
    for pm in re.finditer(rb"/Predictor(?![A-Za-z0-9_#])\s*(?:(\d+)\s+\d+\s+R|(\d+))", norm_bytes):
        if pm.group(1):
            ref_id = int(pm.group(1))
            ref_body = non_stream_norm_objs.get(ref_id)
            if ref_body is None or not re.fullmatch(rb"\d+", ref_body.strip()):
                raise RuntimeError(f"Unresolved indirect /Predictor {ref_id} 0 R (fail-closed)")
            pred = int(ref_body.strip())
        else:
            pred = int(pm.group(2))
        if pred > 1:
            raise RuntimeError(f"Unsupported PDF /DecodeParms /Predictor {pred} > 1 (fail-closed)")


def _check_pdf_decode_parms(norm_dict: bytes, non_stream_norm_objs: dict[int, bytes], obj_id: int) -> None:
    _check_pdf_predictor_fail_closed(norm_dict, non_stream_norm_objs)
    for dm in re.finditer(rb"/DecodeParms(?![A-Za-z0-9_#])\s*", norm_dict):
        rest = norm_dict[dm.end():]
        m_ref = re.match(rb"(\d+)\s+\d+\s+R(?=$|[\s/<>\[\]()%])", rest)
        if m_ref:
            ref_id = int(m_ref.group(1))
            ref_body = non_stream_norm_objs.get(ref_id)
            if ref_body is None:
                raise RuntimeError(f"Unresolved indirect /DecodeParms {ref_id} 0 R in object {obj_id} (fail-closed)")
            _check_pdf_predictor_fail_closed(ref_body, non_stream_norm_objs)
        elif rest.startswith(b"["):
            close_idx = rest.find(b"]", 1)
            if close_idx == -1:
                raise RuntimeError(f"Unterminated /DecodeParms array in object {obj_id} (fail-closed)")
            arr_body = rest[1:close_idx]
            _check_pdf_predictor_fail_closed(arr_body, non_stream_norm_objs)
            for ar in re.finditer(rb"(\d+)\s+\d+\s+R(?=$|[\s/<>\[\]()%])", arr_body):
                ref_id = int(ar.group(1))
                ref_body = non_stream_norm_objs.get(ref_id)
                if ref_body is None:
                    raise RuntimeError(f"Unresolved indirect /DecodeParms array ref {ref_id} 0 R in object {obj_id} (fail-closed)")
                _check_pdf_predictor_fail_closed(ref_body, non_stream_norm_objs)


def _apply_pdf_filters(raw_stream: bytes, filters: list[str]) -> bytes:
    data = raw_stream
    for filt in filters:
        if filt in ("FlateDecode", "Fl"):
            data = _decode_flate_stream(data)
        elif filt in ("ASCIIHexDecode", "AHx"):
            data = _decode_ascii_hex_stream(data)
        elif filt in ("ASCII85Decode", "A85"):
            data = _decode_ascii85_stream(data)
        else:
            raise RuntimeError(f"Unsupported PDF stream /Filter /{filt} (fail-closed)")
    return data


def _parse_pdf_indirect_objects(pdf_bytes: bytes) -> tuple[dict[int, tuple[bytes, bytes, bytes | None]], bytes]:
    """Two-pass PDF indirect object & /ObjStm parser:
    - Normalizes #XX name escapes and strips comments before matching dictionary keys.
    - Resolves indirect /Length, /Filter, and /DecodeParms before reading/decoding streams.
    - Rejects duplicate object numbers, /Encrypt anywhere (including trailer after comments),
      external /F streams, unsupported filters, unconsumed stream data, empty/malformed /ObjStm,
      and non-whitespace trailing payload after %%EOF.
    """
    if b"%PDF-" not in pdf_bytes[:1024]:
        raise RuntimeError("Missing %PDF- header (fail-closed)")

    non_stream_raw: dict[int, bytes] = {}
    non_stream_norm: dict[int, bytes] = {}
    pending_streams: list[tuple[int, bytes, bytes, int, tuple[str, int]]] = []
    seen_obj_nums: set[int] = set()

    obj_pat = re.compile(rb"(?:^|[\r\n\s])(\d+)\s+(\d+)\s+obj(?:\s|<<|\[|\(|/)")
    pos = 0
    n = len(pdf_bytes)
    while pos < n:
        m = obj_pat.search(pdf_bytes, pos)
        if not m:
            break
        obj_num = int(m.group(1))
        if obj_num in seen_obj_nums:
            raise RuntimeError(f"Duplicate PDF object number {obj_num} (fail-closed)")
        seen_obj_nums.add(obj_num)
        body_start = m.end() - 1
        if pdf_bytes[body_start:body_start + 1] in (b" ", b"\t", b"\r", b"\n"):
            body_start += 1
        endobj_idx = pdf_bytes.find(b"endobj", body_start)
        stream_idx = pdf_bytes.find(b"stream", body_start)
        if stream_idx != -1 and (endobj_idx == -1 or stream_idx < endobj_idx):
            raw_dict = pdf_bytes[body_start:stream_idx]
            norm_dict = _normalize_pdf_dict_for_parsing(raw_dict)
            if re.search(rb"/Encrypt(?![A-Za-z0-9_#])", norm_dict):
                raise RuntimeError(f"Encrypted PDF (/Encrypt in object {obj_num}) is unsupported (fail-closed)")
            if re.search(rb"/(?:F|FFilter|FDecodeParms)(?![A-Za-z0-9_#])", norm_dict):
                raise RuntimeError(f"External PDF stream reference (/F) in object {obj_num} is unsupported (fail-closed)")
            s_start = stream_idx + 6
            if s_start < n and pdf_bytes[s_start:s_start + 2] == b"\r\n":
                s_start += 2
            elif s_start < n and pdf_bytes[s_start:s_start + 1] in (b"\n", b"\r"):
                s_start += 1
            else:
                raise RuntimeError(f"Missing EOL after stream keyword in object {obj_num} (fail-closed)")
            m_len_ind = re.search(rb"/Length(?![A-Za-z0-9_#])\s+(\d+)\s+\d+\s+R(?=$|[\s/<>\[\]()%])", norm_dict)
            m_len_dir = re.search(rb"/Length(?![A-Za-z0-9_#])\s+(\d+)(?!\s+\d+\s+R)", norm_dict)
            if m_len_ind:
                len_spec = ("indirect", int(m_len_ind.group(1)))
                m_es = re.search(rb"endstream[\s\r\n]+endobj", pdf_bytes[s_start:])
                if not m_es:
                    raise RuntimeError(f"Missing endstream/endobj for indirect-length stream object {obj_num} (fail-closed)")
                pos = s_start + m_es.end()
            elif m_len_dir:
                slen = int(m_len_dir.group(1))
                len_spec = ("direct", slen)
                e_idx = s_start + slen
                if e_idx > n:
                    raise RuntimeError(f"Out-of-bounds /Length {slen} in PDF stream object {obj_num} (fail-closed)")
                m_tail = re.match(rb"(?:\r\n|\r|\n)?endstream", pdf_bytes[e_idx:e_idx + 20])
                if not m_tail:
                    raise RuntimeError(f"PDF stream /Length {slen} in object {obj_num} does not end at endstream (fail-closed)")
                after_es = e_idx + m_tail.end()
                next_endobj = pdf_bytes.find(b"endobj", after_es)
                if next_endobj == -1:
                    raise RuntimeError(f"Missing endobj after stream in object {obj_num} (fail-closed)")
                pos = next_endobj + 6
            else:
                raise RuntimeError(f"Missing or malformed /Length in PDF stream object {obj_num} (fail-closed)")
            pending_streams.append((obj_num, raw_dict, norm_dict, s_start, len_spec))
        else:
            if endobj_idx == -1:
                raise RuntimeError(f"Missing endobj for PDF object {obj_num} (fail-closed)")
            raw_body = pdf_bytes[body_start:endobj_idx]
            norm_body = _normalize_pdf_dict_for_parsing(raw_body)
            if re.search(rb"/Encrypt(?![A-Za-z0-9_#])", norm_body):
                raise RuntimeError(f"Encrypted PDF (/Encrypt in object {obj_num}) is unsupported (fail-closed)")
            non_stream_raw[obj_num] = raw_body
            non_stream_norm[obj_num] = norm_body
            pos = endobj_idx + 6

    objects: dict[int, tuple[bytes, bytes, bytes | None]] = {}
    for obj_num, raw_body in non_stream_raw.items():
        objects[obj_num] = (raw_body, non_stream_norm[obj_num], None)

    stream_spans: list[tuple[int, int]] = []
    for obj_num, raw_dict, norm_dict, s_start, len_spec in pending_streams:
        kind_l, val_l = len_spec
        if kind_l == "direct":
            slen = val_l
        else:
            ref_body = non_stream_norm.get(val_l)
            if ref_body is None:
                raise RuntimeError(f"Unresolved indirect /Length {val_l} 0 R in object {obj_num} (fail-closed)")
            s_val = ref_body.strip()
            if not re.fullmatch(rb"\d+", s_val):
                raise RuntimeError(f"Invalid indirect /Length {val_l} 0 R body {s_val!r} in object {obj_num} (fail-closed)")
            slen = int(s_val)
        e_idx = s_start + slen
        if e_idx > n:
            raise RuntimeError(f"Resolved /Length {slen} out of bounds in object {obj_num} (fail-closed)")
        if not re.match(rb"(?:\r\n|\r|\n)?endstream(?:\s|$)", pdf_bytes[e_idx:e_idx + 20]):
            raise RuntimeError(f"Resolved /Length {slen} in object {obj_num} does not end at endstream (fail-closed)")
        raw_stream = pdf_bytes[s_start:e_idx]
        stream_spans.append((s_start, e_idx))
        _check_pdf_decode_parms(norm_dict, non_stream_norm, obj_num)
        filters = _resolve_pdf_filters(norm_dict, non_stream_norm)
        dec = _apply_pdf_filters(raw_stream, filters)
        objects[obj_num] = (raw_dict, norm_dict, dec)

    # Build exact non-stream byte view (stream payloads blanked to spaces)
    non_stream_buf = bytearray(pdf_bytes)
    for a_s, b_s in stream_spans:
        non_stream_buf[a_s:b_s] = b" " * (b_s - a_s)
    non_stream_bytes = bytes(non_stream_buf)

    # Require %%EOF and reject any non-whitespace trailing payload after final %%EOF
    last_eof = non_stream_bytes.rfind(b"%%EOF")
    if last_eof == -1:
        raise RuntimeError("Missing %%EOF marker in PDF (fail-closed)")
    if pdf_bytes[last_eof + 5:].strip(b" \t\r\n"):
        raise RuntimeError("Non-whitespace trailing payload after PDF %%EOF (fail-closed)")

    # Fail closed on /Encrypt in any trailer dictionary (including after comments or with #XX escapes)
    for tm in re.finditer(rb"(?<![A-Za-z0-9_])trailer(?![A-Za-z0-9_])", non_stream_bytes):
        j_t = tm.end()
        while j_t < n:
            if non_stream_bytes[j_t] in b" \t\r\n\f\x00":
                j_t += 1
            elif non_stream_bytes[j_t] == ord("%"):
                nl = non_stream_bytes.find(b"\n", j_t)
                j_t = n if nl == -1 else nl + 1
            else:
                break
        if non_stream_bytes[j_t:j_t + 2] == b"<<":
            raw_t_dict = _extract_balanced_dict(non_stream_bytes, j_t)
            norm_t_dict = _normalize_pdf_dict_for_parsing(raw_t_dict)
            if re.search(rb"/Encrypt(?![A-Za-z0-9_#])", norm_t_dict):
                raise RuntimeError("Encrypted PDF (/Encrypt in trailer) is unsupported (fail-closed)")

    # Unpack PDF 1.5+ compressed /ObjStm object streams (fail closed on empty, duplicate, or malformed /ObjStm)
    unpacked: dict[int, tuple[bytes, bytes, bytes | None]] = {}
    for obj_id, (raw_d, norm_d, s_bytes) in list(objects.items()):
        if not re.search(rb"/Type\s*/ObjStm(?![A-Za-z0-9_#])", norm_d):
            continue
        if s_bytes is None or len(s_bytes) == 0:
            raise RuntimeError(f"Malformed PDF /ObjStm object {obj_id}: missing or empty stream body (fail-closed)")
        m_n = re.search(rb"/N(?![A-Za-z0-9_#])\s+(\d+)", norm_d)
        m_first = re.search(rb"/First(?![A-Za-z0-9_#])\s+(\d+)", norm_d)
        if not (m_n and m_first):
            raise RuntimeError(f"Malformed PDF /ObjStm object {obj_id}: missing /N or /First (fail-closed)")
        cnt = int(m_n.group(1))
        first = int(m_first.group(1))
        if cnt <= 0 or first <= 0 or first > len(s_bytes):
            raise RuntimeError(
                f"Malformed PDF /ObjStm object {obj_id}: empty or out-of-bounds /N={cnt} or /First={first} (fail-closed)"
            )
        header_slice = s_bytes[:first]
        if not re.fullmatch(rb"[\s\d]+", header_slice):
            raise RuntimeError(f"Malformed PDF /ObjStm object {obj_id}: non-integer bytes in header (fail-closed)")
        header_ints = [int(x) for x in re.findall(rb"\d+", header_slice)]
        if len(header_ints) != 2 * cnt:
            raise RuntimeError(
                f"Malformed PDF /ObjStm object {obj_id}: header int count {len(header_ints)} != 2*{cnt} (fail-closed)"
            )
        pairs = [(header_ints[2 * i], header_ints[2 * i + 1]) for i in range(cnt)]
        for idx, (sub_num, rel_off) in enumerate(pairs):
            if sub_num in objects or sub_num in unpacked:
                raise RuntimeError(f"Duplicate PDF object number {sub_num} inside /ObjStm {obj_id} (fail-closed)")
            start_o = first + rel_off
            end_o = (first + pairs[idx + 1][1]) if idx + 1 < cnt else len(s_bytes)
            if not (first <= start_o < end_o <= len(s_bytes)):
                raise RuntimeError(
                    f"Malformed PDF /ObjStm object {obj_id}: invalid sub-object {sub_num} bounds [{start_o}, {end_o}] vs len {len(s_bytes)} (fail-closed)"
                )
            sub_raw = s_bytes[start_o:end_o]
            if not sub_raw.strip():
                raise RuntimeError(f"Malformed PDF /ObjStm object {obj_id}: empty sub-object {sub_num} body (fail-closed)")
            sub_norm = _normalize_pdf_dict_for_parsing(sub_raw)
            if re.search(rb"/Encrypt(?![A-Za-z0-9_#])", sub_norm):
                raise RuntimeError(f"Encrypted PDF (/Encrypt in /ObjStm sub-object {sub_num}) is unsupported (fail-closed)")
            unpacked[sub_num] = (sub_raw, sub_norm, None)
    objects.update(unpacked)
    return objects, non_stream_bytes


def _decode_utf16be_hex(hex_bytes: bytes) -> str:
    h = re.sub(rb"\s+", b"", hex_bytes)
    if len(h) % 2 == 1:
        h += b"0"
    raw = bytes.fromhex(h.decode("ascii"))
    if len(raw) == 1:
        return chr(raw[0])
    if len(raw) % 2 == 1:
        raw = b"\x00" + raw
    return raw.decode("utf-16-be", errors="replace")


def _parse_tounicode_cmap(cmap_bytes: bytes) -> dict:
    """Parse a PDF ToUnicode CMap stream (codespacerange, beginbfchar, beginbfrange)."""
    code_lengths: set[int] = set()
    mapping: dict[tuple[int, int], str] = {}

    for block in re.findall(rb"begincodespacerange(.*?)endcodespacerange", cmap_bytes, re.DOTALL):
        for m in re.finditer(rb"<([0-9A-Fa-f\s]+)>\s*<([0-9A-Fa-f\s]+)>", block):
            s_hex = re.sub(rb"\s+", b"", m.group(1))
            if len(s_hex) >= 2 and len(s_hex) % 2 == 0:
                code_lengths.add(len(s_hex) // 2)

    for block in re.findall(rb"beginbfchar(.*?)endbfchar", cmap_bytes, re.DOTALL):
        for m in re.finditer(rb"<([0-9A-Fa-f\s]+)>\s*<([0-9A-Fa-f\s]+)>", block):
            src_hex = re.sub(rb"\s+", b"", m.group(1))
            dst_hex = re.sub(rb"\s+", b"", m.group(2))
            if not src_hex or not dst_hex:
                continue
            if len(src_hex) % 2 == 1:
                src_hex = b"0" + src_hex
            blen = len(src_hex) // 2
            code_lengths.add(blen)
            mapping[(blen, int(src_hex, 16))] = _decode_utf16be_hex(dst_hex)

    for block in re.findall(rb"beginbfrange(.*?)endbfrange", cmap_bytes, re.DOTALL):
        pos = 0
        bn = len(block)
        while pos < bn:
            m = re.search(rb"<([0-9A-Fa-f\s]+)>\s*<([0-9A-Fa-f\s]+)>\s*(\[|<)", block[pos:])
            if not m:
                break
            src1_hex = re.sub(rb"\s+", b"", m.group(1))
            src2_hex = re.sub(rb"\s+", b"", m.group(2))
            if len(src1_hex) % 2 == 1:
                src1_hex = b"0" + src1_hex
            if len(src2_hex) % 2 == 1:
                src2_hex = b"0" + src2_hex
            blen = len(src1_hex) // 2
            code_lengths.add(blen)
            c_start = int(src1_hex, 16)
            c_end = int(src2_hex, 16)
            delim_pos = pos + m.end() - 1
            if m.group(3) == b"[":
                close_arr = block.find(b"]", delim_pos + 1)
                if close_arr == -1:
                    break
                arr_items = re.findall(rb"<([0-9A-Fa-f\s]+)>", block[delim_pos + 1:close_arr])
                for idx, dst_hex in enumerate(arr_items):
                    c_cur = c_start + idx
                    if c_cur > c_end:
                        break
                    mapping[(blen, c_cur)] = _decode_utf16be_hex(dst_hex)
                pos = close_arr + 1
            else:
                close_gt = block.find(b">", delim_pos + 1)
                if close_gt == -1:
                    break
                dst_hex = re.sub(rb"\s+", b"", block[delim_pos + 1:close_gt])
                if len(dst_hex) % 2 == 1:
                    dst_hex = b"0" + dst_hex
                dst_raw = bytes.fromhex(dst_hex.decode("ascii"))
                if len(dst_raw) <= 2:
                    base_cp = int.from_bytes(dst_raw, "big")
                    for c_cur in range(c_start, min(c_end + 1, c_start + 65536)):
                        cp = base_cp + (c_cur - c_start)
                        try:
                            mapping[(blen, c_cur)] = chr(cp)
                        except ValueError:
                            pass
                else:
                    prefix = dst_raw[:-2]
                    tail_base = int.from_bytes(dst_raw[-2:], "big")
                    for c_cur in range(c_start, min(c_end + 1, c_start + 65536)):
                        tail_val = (tail_base + (c_cur - c_start)) & 0xFFFF
                        cur_bytes = prefix + tail_val.to_bytes(2, "big")
                        mapping[(blen, c_cur)] = cur_bytes.decode("utf-16-be", errors="replace")
                pos = close_gt + 1

    lengths_sorted = sorted(code_lengths, reverse=True) if code_lengths else [2, 1]
    return {"lengths": lengths_sorted, "map": mapping, "raw": cmap_bytes}


def _decode_bytes_with_cmap(raw: bytes, cmap: dict | None) -> str:
    if not cmap or not cmap["map"]:
        if len(raw) >= 2 and len(raw) % 2 == 0 and all(raw[k] == 0 for k in range(0, len(raw), 2)):
            return raw[1::2].decode("latin-1", errors="replace")
        return raw.decode("latin-1", errors="replace")
    cmap_map = cmap["map"]
    lengths = cmap["lengths"]
    out = []
    i = 0
    n = len(raw)
    while i < n:
        matched = False
        for blen in lengths:
            if i + blen <= n:
                code = int.from_bytes(raw[i:i + blen], "big")
                val = cmap_map.get((blen, code))
                if val is not None:
                    out.append(val)
                    i += blen
                    matched = True
                    break
        if not matched:
            step = lengths[-1] if lengths and i + lengths[-1] <= n else 1
            if step == 1:
                b = raw[i]
                if 32 <= b <= 126:
                    out.append(chr(b))
            i += step
    return "".join(out)


def _extract_balanced_dict(data: bytes, start_idx: int) -> bytes:
    """Given start_idx pointing at `<<`, return slice through matching `>>`."""
    depth = 0
    i = start_idx
    n = len(data)
    while i < n - 1:
        if data[i:i + 2] == b"<<":
            depth += 1
            i += 2
        elif data[i:i + 2] == b">>":
            depth -= 1
            i += 2
            if depth == 0:
                return data[start_idx:i]
        else:
            i += 1
    return data[start_idx:]


def _decode_pdf_string_bytes(raw: bytes) -> str:
    if raw.startswith(b"\xfe\xff"):
        body = raw[2:]
        if len(body) % 2 == 1:
            body += b"\x00"
        return body.decode("utf-16-be", errors="replace")
    if raw.startswith(b"\xff\xfe"):
        body = raw[2:]
        if len(body) % 2 == 1:
            body += b"\x00"
        return body.decode("utf-16-le", errors="replace")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("latin-1", errors="replace")


def _extract_dict_strings_and_names(data: bytes) -> list[str]:
    """Extract all (...) literal strings, <...> hex strings, percent-decoded URIs, comments,
    and hex-unescaped PDF name objects from PDF dictionaries (skipping /ID arrays)."""
    found: list[str] = []
    i = 0
    n = len(data)
    last_name = b""

    def push_str(s: str, is_uri: bool) -> None:
        if s:
            found.append(s)
            if is_uri or re.search(r"%[0-9A-Fa-f]{2}", s):
                unq = urllib.parse.unquote(s)
                if unq != s:
                    found.append(unq)

    while i < n:
        c = data[i]
        if c in (9, 10, 12, 13, 32):
            i += 1
            continue
        if c == ord("%"):
            nl = data.find(b"\n", i)
            end_c = n if nl == -1 else nl
            comm = _decode_pdf_string_bytes(data[i + 1:end_c].rstrip(b"\r"))
            if comm:
                found.append(comm)
            i = n if nl == -1 else nl + 1
            continue
        if c == ord("/"):
            j = i + 1
            while j < n and data[j] not in b" \t\r\n\f/<>[]()%":
                j += 1
            raw_nm = data[i + 1:j]
            last_name = raw_nm
            if b"#" in raw_nm or len(raw_nm) >= 3:
                found.append(_unescape_pdf_name_bytes(raw_nm))
            i = j
            continue
        if c == ord("[") and last_name == b"ID":
            close_b = data.find(b"]", i + 1)
            i = n if close_b == -1 else close_b + 1
            last_name = b""
            continue
        if c == ord("<") and i + 1 < n and data[i + 1] == ord("<"):
            i += 2
            last_name = b""
            continue
        if c == ord(">") and i + 1 < n and data[i + 1] == ord(">"):
            i += 2
            last_name = b""
            continue
        if c == ord("("):
            is_uri = (last_name == b"URI")
            i += 1
            depth = 1
            buf = bytearray()
            while i < n and depth > 0:
                ch = data[i]
                if ch == 92 and i + 1 < n:
                    buf.append(ch); buf.append(data[i + 1]); i += 2
                elif ch == ord("("):
                    depth += 1; buf.append(ch); i += 1
                elif ch == ord(")"):
                    depth -= 1
                    if depth > 0:
                        buf.append(ch)
                    i += 1
                else:
                    buf.append(ch); i += 1
            push_str(_decode_pdf_string_bytes(_unescape_pdf_literal_bytes(bytes(buf))), is_uri)
            last_name = b""
            continue
        if c == ord("<"):
            is_uri = (last_name == b"URI")
            j = data.find(b">", i + 1)
            if j == -1:
                break
            hex_body = re.sub(rb"\s+", b"", data[i + 1:j])
            if hex_body and re.fullmatch(rb"[0-9A-Fa-f]+", hex_body):
                if len(hex_body) % 2 == 1:
                    hex_body += b"0"
                try:
                    raw_h = bytes.fromhex(hex_body.decode("ascii"))
                    push_str(_decode_pdf_string_bytes(raw_h), is_uri)
                except ValueError:
                    pass
            i = j + 1
            last_name = b""
            continue
        i += 1
    return found


def _resolve_font_table_from_resources(res_bytes: bytes, objects: dict, font_cmaps: dict[int, dict]) -> dict[bytes, dict]:
    font_map: dict[bytes, dict] = {}
    m_f = re.search(rb"/Font\s*(?:(\d+)\s+\d+\s+R|<<)", res_bytes)
    if not m_f:
        return font_map
    if m_f.group(1):
        fdict_obj = objects.get(int(m_f.group(1)))
        fdict_bytes = fdict_obj[1] if fdict_obj else b""
    else:
        fdict_bytes = _extract_balanced_dict(res_bytes, m_f.end() - 2)
    for fm in re.finditer(rb"/([^\s/<>\[\]()]+)\s+(\d+)\s+\d+\s+R", fdict_bytes):
        fname = fm.group(1)
        fobj_num = int(fm.group(2))
        if fobj_num in font_cmaps:
            font_map[fname] = font_cmaps[fobj_num]
    return font_map


def _parse_int_kern(num_bytes: bytes) -> int:
    """Parse integer part of a PDF TJ kern number without using floats."""
    s = num_bytes.decode("ascii", errors="ignore").strip()
    if not s:
        return 0
    neg = s.startswith("-")
    if s[0] in ("+", "-"):
        s = s[1:]
    int_part = s.split(".", 1)[0]
    val = int(int_part) if int_part.isdigit() else 0
    return -val if neg else val


def _extract_text_from_content_stream(
    stream: bytes,
    font_map: dict[bytes, dict],
    fallback_cmaps: dict[bytes, dict],
    xobjects: dict[bytes, tuple[bytes, dict[bytes, dict]]],
) -> str:
    """Tokenize a PDF content stream and decode Tf/Tj/TJ/'/\" strings, inline dicts (/ActualText),
    and comments via ToUnicode CMaps."""
    out_parts: list[str] = []
    active_cmap: dict | None = None
    operands: list[tuple[str, object]] = []
    i = 0
    n = len(stream)

    def flush_space() -> None:
        if out_parts and not out_parts[-1].endswith((" ", "\n")):
            out_parts.append(" ")

    def flush_newline() -> None:
        if out_parts and not out_parts[-1].endswith("\n"):
            out_parts.append("\n")

    def read_literal(idx: int) -> tuple[bytes, int]:
        idx += 1
        depth = 1
        buf = bytearray()
        while idx < n and depth > 0:
            c = stream[idx]
            if c == 92 and idx + 1 < n:
                buf.append(c); buf.append(stream[idx + 1]); idx += 2
            elif c == ord("("):
                depth += 1; buf.append(c); idx += 1
            elif c == ord(")"):
                depth -= 1
                if depth > 0:
                    buf.append(c)
                idx += 1
            else:
                buf.append(c); idx += 1
        return _unescape_pdf_literal_bytes(bytes(buf)), idx

    def read_hex(idx: int) -> tuple[bytes, int]:
        j = stream.find(b">", idx + 1)
        if j == -1:
            return b"", n
        hex_s = re.sub(rb"\s+", b"", stream[idx + 1:j])
        if len(hex_s) % 2 == 1:
            hex_s += b"0"
        try:
            raw = bytes.fromhex(hex_s.decode("ascii"))
        except ValueError:
            raw = b""
        return raw, j + 1

    while i < n:
        c = stream[i]
        if c in (9, 10, 12, 13, 32):
            i += 1
            continue
        if c == ord("%"):
            nl = stream.find(b"\n", i)
            end_c = n if nl == -1 else nl
            comm = _decode_pdf_string_bytes(stream[i + 1:end_c].rstrip(b"\r"))
            if comm:
                flush_newline()
                out_parts.append(comm)
                flush_newline()
            i = n if nl == -1 else nl + 1
            continue
        if c == ord("<") and i + 1 < n and stream[i + 1] == ord("<"):
            d_slice = _extract_balanced_dict(stream, i)
            # Extract inline dictionary strings (e.g. /ActualText, /Alt, /E in BDC marked content)
            inline_items = _extract_dict_strings_and_names(d_slice)
            if inline_items:
                flush_newline()
                out_parts.append(" ".join(inline_items))
                flush_newline()
            i += len(d_slice)
            continue
        if c == ord("<"):
            raw, i = read_hex(i)
            operands.append(("str", raw))
            continue
        if c == ord("("):
            raw, i = read_literal(i)
            operands.append(("str", raw))
            continue
        if c == ord("["):
            i += 1
            arr_items: list[tuple[str, object]] = []
            while i < n:
                ch = stream[i]
                if ch in (9, 10, 12, 13, 32):
                    i += 1
                elif ch == ord("]"):
                    i += 1
                    break
                elif ch == ord("("):
                    raw, i = read_literal(i)
                    arr_items.append(("str", raw))
                elif ch == ord("<") and i + 1 < n and stream[i + 1] != ord("<"):
                    raw, i = read_hex(i)
                    arr_items.append(("str", raw))
                elif ch in b"+-0123456789.":
                    j = i + 1
                    while j < n and stream[j] in b"+-0123456789.":
                        j += 1
                    arr_items.append(("num", _parse_int_kern(stream[i:j])))
                    i = j
                else:
                    i += 1
            operands.append(("arr", arr_items))
            continue
        if c == ord("/"):
            j = i + 1
            while j < n and stream[j] not in b" \t\r\n\f/<>[]()%":
                j += 1
            operands.append(("name", stream[i + 1:j]))
            i = j
            continue
        if c in b"+-0123456789.":
            j = i + 1
            while j < n and stream[j] in b"+-0123456789.":
                j += 1
            operands.append(("num", _parse_int_kern(stream[i:j])))
            i = j
            continue
        j = i + 1
        while j < n and stream[j] not in b" \t\r\n\f/<>[]()%":
            j += 1
        op = stream[i:j]
        i = j

        if op == b"Tf":
            if len(operands) >= 2 and operands[-2][0] == "name":
                fname = operands[-2][1]
                active_cmap = font_map.get(fname) or fallback_cmaps.get(fname)
            operands.clear()
        elif op in (b"Tj", b"'", b'"'):
            if op in (b"'", b'"'):
                flush_newline()
            if operands and operands[-1][0] == "str":
                out_parts.append(_decode_bytes_with_cmap(operands[-1][1], active_cmap))
            operands.clear()
        elif op == b"TJ":
            if operands and operands[-1][0] == "arr":
                for kind, val in operands[-1][1]:
                    if kind == "str":
                        out_parts.append(_decode_bytes_with_cmap(val, active_cmap))
                    elif kind == "num" and val < -120:
                        flush_space()
            operands.clear()
        elif op in (b"Td", b"TD", b"Tm"):
            if op == b"Tm" and len(operands) >= 6:
                flush_space()
            elif len(operands) >= 2 and operands[-1][0] == "num" and operands[-1][1] != 0:
                flush_newline()
            else:
                flush_space()
            operands.clear()
        elif op in (b"T*", b"ET"):
            flush_newline()
            operands.clear()
        elif op == b"Do":
            if operands and operands[-1][0] == "name":
                xname = operands[-1][1]
                if xname in xobjects:
                    xstream, xfonts = xobjects[xname]
                    merged_fonts = dict(font_map)
                    merged_fonts.update(xfonts)
                    out_parts.append(_extract_text_from_content_stream(xstream, merged_fonts, fallback_cmaps, {}))
            operands.clear()
        else:
            operands.clear()

    return "".join(out_parts)


def extract_pdf_text_with_tounicode(pdf_bytes: bytes) -> tuple[str, dict]:
    """Pure-stdlib PDF /ObjStm + /ToUnicode CMap prose, metadata, comment, and name extractor."""
    objects, non_stream_bytes = _parse_pdf_indirect_objects(pdf_bytes)

    cmap_by_obj: dict[int, dict] = {}
    for obj_num, (_, _, s_bytes) in objects.items():
        if s_bytes is not None and (b"beginbfchar" in s_bytes or b"beginbfrange" in s_bytes):
            cmap_by_obj[obj_num] = _parse_tounicode_cmap(s_bytes)

    font_cmaps: dict[int, dict] = {}
    for obj_num, (_, norm_d, _) in objects.items():
        m_tu = re.search(rb"/ToUnicode\s+(\d+)\s+\d+\s+R", norm_d)
        if m_tu:
            tu_num = int(m_tu.group(1))
            if tu_num in cmap_by_obj:
                font_cmaps[obj_num] = cmap_by_obj[tu_num]

    global_font_map: dict[bytes, dict] = {}
    for _, (_, norm_d, _) in objects.items():
        if b"/Font" in norm_d:
            global_font_map.update(_resolve_font_table_from_resources(norm_d, objects, font_cmaps))

    def get_resources_bytes(obj_dict: bytes) -> bytes:
        m_r = re.search(rb"/Resources\s*(?:(\d+)\s+\d+\s+R|<<)", obj_dict)
        if m_r:
            if m_r.group(1):
                robj = objects.get(int(m_r.group(1)))
                return robj[1] if robj else b""
            return _extract_balanced_dict(obj_dict, m_r.end() - 2)
        m_p = re.search(rb"/Parent\s+(\d+)\s+\d+\s+R", obj_dict)
        if m_p:
            pobj = objects.get(int(m_p.group(1)))
            if pobj:
                return get_resources_bytes(pobj[1])
        return b""

    def resolve_xobjects(res_bytes: bytes) -> dict[bytes, tuple[bytes, dict[bytes, dict]]]:
        xobjs: dict[bytes, tuple[bytes, dict[bytes, dict]]] = {}
        m_x = re.search(rb"/XObject\s*(?:(\d+)\s+\d+\s+R|<<)", res_bytes)
        if not m_x:
            return xobjs
        if m_x.group(1):
            xdict_obj = objects.get(int(m_x.group(1)))
            xdict_bytes = xdict_obj[1] if xdict_obj else b""
        else:
            xdict_bytes = _extract_balanced_dict(res_bytes, m_x.end() - 2)
        for xm in re.finditer(rb"/([^\s/<>\[\]()]+)\s+(\d+)\s+\d+\s+R", xdict_bytes):
            xname = xm.group(1)
            xobj = objects.get(int(xm.group(2)))
            if xobj and xobj[2] is not None and re.search(rb"/Subtype\s*/Form\b", xobj[1]):
                xres = get_resources_bytes(xobj[1])
                xfonts = _resolve_font_table_from_resources(xres, objects, font_cmaps)
                xobjs[xname] = (xobj[2], xfonts)
        return xobjs

    extracted_chunks: list[str] = []
    consumed_streams: set[int] = set()
    page_count = 0
    for obj_num in sorted(objects.keys()):
        _, norm_d, _ = objects[obj_num]
        if not re.search(rb"/Type\s*/Page(?![a-zA-Z])", norm_d):
            continue
        page_count += 1
        res_bytes = get_resources_bytes(norm_d)
        p_fonts = _resolve_font_table_from_resources(res_bytes, objects, font_cmaps)
        p_xobjs = resolve_xobjects(res_bytes)

        c_refs: list[int] = []
        m_c_arr = re.search(rb"/Contents\s*\[(.*?)\]", norm_d, re.DOTALL)
        if m_c_arr:
            c_refs = [int(x) for x in re.findall(rb"(\d+)\s+\d+\s+R", m_c_arr.group(1))]
        else:
            m_c_one = re.search(rb"/Contents\s+(\d+)\s+\d+\s+R", norm_d)
            if m_c_one:
                c_refs = [int(m_c_one.group(1))]
        for cref in c_refs:
            cobj = objects.get(cref)
            if cobj and cobj[2] is not None:
                consumed_streams.add(cref)
                extracted_chunks.append(_extract_text_from_content_stream(cobj[2], p_fonts, global_font_map, p_xobjs))

    stream_count = 0
    for obj_num in sorted(objects.keys()):
        _, norm_d, s_bytes = objects[obj_num]
        if s_bytes is None:
            continue
        stream_count += 1
        if obj_num in consumed_streams or obj_num in cmap_by_obj:
            continue
        if re.search(rb"/Type\s*/ObjStm\b", norm_d) or re.search(rb"/Type\s*/XRef\b", norm_d):
            continue
        if b"/FontFile" in norm_d or re.search(rb"/Subtype\s*/(?:CIDFontType|Type1C|OpenType)", norm_d):
            continue
        if b"BT" in s_bytes and (b"Tj" in s_bytes or b"TJ" in s_bytes or b"BDC" in s_bytes):
            extracted_chunks.append(_extract_text_from_content_stream(s_bytes, global_font_map, global_font_map, {}))
        else:
            extracted_chunks.append(_decode_pdf_string_bytes(s_bytes))

    metadata_strings = 0
    for obj_num in sorted(objects.keys()):
        raw_d, _, _ = objects[obj_num]
        d_strs = _extract_dict_strings_and_names(raw_d)
        if d_strs:
            metadata_strings += len(d_strs)
            extracted_chunks.extend(d_strs)

    # Inspect trailer dictionaries outside obj...endobj (allowing comments before <<)
    n_ns = len(non_stream_bytes)
    for tm in re.finditer(rb"(?<![A-Za-z0-9_])trailer(?![A-Za-z0-9_])", non_stream_bytes):
        j_t = tm.end()
        while j_t < n_ns:
            if non_stream_bytes[j_t] in b" \t\r\n\f\x00":
                j_t += 1
            elif non_stream_bytes[j_t] == ord("%"):
                nl = non_stream_bytes.find(b"\n", j_t)
                j_t = n_ns if nl == -1 else nl + 1
            else:
                break
        if non_stream_bytes[j_t:j_t + 2] == b"<<":
            t_dict = _extract_balanced_dict(non_stream_bytes, j_t)
            t_strs = _extract_dict_strings_and_names(t_dict)
            if t_strs:
                metadata_strings += len(t_strs)
                extracted_chunks.extend(t_strs)

    # Scan top-level PDF comments outside stream payloads
    for cm in re.finditer(rb"(?m)%([^\r\n]*)", non_stream_bytes):
        comm_txt = _decode_pdf_string_bytes(cm.group(1))
        if comm_txt:
            extracted_chunks.append(comm_txt)

    stats = {
        "stream_count": stream_count,
        "cmap_count": len(cmap_by_obj),
        "font_cmap_count": len(font_cmaps),
        "page_count": page_count,
        "metadata_string_count": metadata_strings,
        "cmaps": list(cmap_by_obj.values()),
    }
    return "\n".join(extracted_chunks), stats


def scan_bundle_hygiene(
    bundle_root: pathlib.Path,
    self_path: pathlib.Path | None = None,
) -> tuple[list[str], dict]:
    """Fail-closed zero-exemption hygiene scanner over every directory and regular file in a bundle."""
    hits: list[str] = []
    text_scanned = 0
    pdf_scanned = 0
    unrecognized_count = 0
    bytecode_violations = 0
    self_scanned = False

    def on_err(err: OSError) -> None:
        raise RuntimeError(f"Filesystem walk error during hygiene scan: {err}")

    for dirpath, dirnames, filenames in os.walk(bundle_root, onerror=on_err, followlinks=False):
        dp = pathlib.Path(dirpath)
        dirnames.sort()
        # Skip ONLY a real top-level .git directory (never nested, never symlink)
        if dp == bundle_root and ".git" in dirnames:
            git_st = os.lstat(bundle_root / ".git")
            if stat.S_ISDIR(git_st.st_mode) and not stat.S_ISLNK(git_st.st_mode):
                dirnames.remove(".git")
        for dname in dirnames:
            rel_d = (dp / dname).relative_to(bundle_root).as_posix()
            hits.extend(scan_text_hygiene(rel_d, f"{rel_d}[dirname]"))
            if dname == "__pycache__":
                hits.append(f"{rel_d}: forbidden Python bytecode cache directory")
                bytecode_violations += 1
        for fname in sorted(filenames):
            fp = dp / fname
            rel = fp.relative_to(bundle_root).as_posix()
            hits.extend(scan_text_hygiene(rel, f"{rel}[filename]"))
            ext = fp.suffix.lower()
            if ext in (".pyc", ".pyo"):
                hits.append(f"{rel}: forbidden Python bytecode file")
                bytecode_violations += 1
                continue
            if ext == ".pdf":
                pdf_txt, _ = extract_pdf_text_with_tounicode(fp.read_bytes())
                hits.extend(scan_pdf_text_hygiene(pdf_txt, rel))
                pdf_scanned += 1
                continue
            if ext in ALLOWED_TEXT_EXTS or (ext == "" and fname in ALLOWED_EXTENSIONLESS_FILES):
                if self_path is not None and fp.resolve() == self_path:
                    self_scanned = True
                txt = fp.read_text(encoding="utf-8", errors="strict")
                hits.extend(scan_text_hygiene(txt, rel))
                text_scanned += 1
                continue
            # Fail closed on ANY unrecognized file extension, and still scan bytes for leaked tokens
            unrecognized_count += 1
            hits.append(f"{rel}: unrecognized file extension {ext!r} (fail-closed)")
            raw_bytes = fp.read_bytes()
            try:
                raw_txt = raw_bytes.decode("utf-8")
            except UnicodeDecodeError:
                raw_txt = raw_bytes.decode("latin-1", errors="replace")
            hits.extend(scan_text_hygiene(raw_txt, rel))

    info = {
        "self_scanned": self_scanned,
        "text_files_scanned": text_scanned,
        "pdf_files_scanned": pdf_scanned,
        "unrecognized_files": unrecognized_count,
        "bytecode_violations": bytecode_violations,
    }
    return hits, info


def run_cmd(cmd: list[str], env: dict | None = None, cwd: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, cwd=cwd)


def resolve_cxx() -> str:
    env_cxx = os.environ.get("CXX_BIN")
    if env_cxx and os.access(env_cxx, os.X_OK):
        return env_cxx
    for cand in ("clang++", "g++"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C++17 compiler found")


def resolve_lean_bin() -> str:
    env_tc = os.environ.get("LEAN_TOOLCHAIN_BIN")
    if env_tc and os.access(os.path.join(env_tc, "lean"), os.X_OK):
        return os.path.join(env_tc, "lean")
    default_lean = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    if os.access(default_lean, os.X_OK):
        return default_lean
    cand = shutil.which("lean")
    if cand:
        return cand
    raise RuntimeError("Could not locate Lean 4.36.0 binary for statement-fidelity controls")


def write_constants_file(path: pathlib.Path, mapping: dict) -> None:
    lines = [f"{k}={v}\n" for k, v in mapping.items()]
    path.write_text("".join(lines), encoding="utf-8")


def _make_statement_stub(
    n0_val: int,
    main_bound: str,
    include_symmetry: bool,
    outdeg_expr: str = "countFin (fun w => D.arc v w)",
    extra_reach_ctor: str = "",
    extra_digraph_field: str = "",
    prefix_extra: str = "",
) -> str:
    sym_conj = "(∀ u v : Fin n, D.arc u v = D.arc v u) ∧ " if include_symmetry else ""
    sym_conj_ep = "(∀ u v : Fin (k + 1), D.arc u v = D.arc v u) ∧ " if include_symmetry else ""
    return f"""{prefix_extra}namespace KStrongThresholdCert
structure Digraph (n : Nat) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, arc v v = false{extra_digraph_field}
def countFin {{n : Nat}} (p : Fin n → Bool) : Nat := (List.finRange n).countP p
def outDeg {{n : Nat}} (D : Digraph n) (v : Fin n) : Nat := {outdeg_expr}
def inDeg {{n : Nat}} (D : Digraph n) (v : Fin n) : Nat := countFin (fun w => D.arc w v)
def HasMinSemiDeg {{n : Nat}} (D : Digraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, d ≤ outDeg D v ∧ d ≤ inDeg D v
def IsOriented {{n : Nat}} (T : Digraph n) : Prop :=
  ∀ u v : Fin n, ¬ (T.arc u v = true ∧ T.arc v u = true)
def IsOrientation {{n : Nat}} (T D : Digraph n) : Prop :=
  IsOriented T ∧
  (∀ u v : Fin n, T.arc u v = true → D.arc u v = true) ∧
  (∀ u v : Fin n, D.arc u v = true → D.arc v u = false → T.arc u v = true) ∧
  (∀ u v : Fin n, D.arc u v = true → D.arc v u = true → T.arc u v = true ∨ T.arc v u = true)
inductive ReachAvoiding {{n : Nat}} (D : Digraph n) (S : Fin n → Bool) : Fin n → Fin n → Prop
  | refl {{u : Fin n}} (hu : S u = false) : ReachAvoiding D S u u
  | step {{u v w : Fin n}} (hu : S u = false) (huv : D.arc u v = true)
      (hvw : ReachAvoiding D S v w) : ReachAvoiding D S u w{extra_reach_ctor}
def IsKStrong {{n : Nat}} (D : Digraph n) (k : Nat) : Prop :=
  k + 1 ≤ n ∧
  ∀ (S : Fin n → Bool), countFin S < k →
    ∀ u v : Fin n, S u = false → S v = false → ReachAvoiding D S u v
def n0_threshold : Nat := {n0_val}
axiom exact_k_strong_orientation_threshold :
  ∀ (n k : Nat), n0_threshold ≤ n → 1 ≤ k → {main_bound} →
  ∀ (D : Digraph n), HasMinSemiDeg D ((n + k - 1) / 2) →
  ∃ (T : Digraph n), IsOrientation T D ∧ IsKStrong T k
axiom sharpness_counterexample :
  ∀ (n k : Nat), 1 ≤ k → k + 2 ≤ n → n ≤ 3 * k →
  ∃ (D : Digraph n), {sym_conj}HasMinSemiDeg D ((n + k - 1) / 2) ∧
    ∀ (T : Digraph n), IsOrientation T D → ¬ IsKStrong T k
axiom sharpness_endpoint :
  ∀ (k : Nat), 1 ≤ k →
  ∃ (D : Digraph (k + 1)), {sym_conj_ep}HasMinSemiDeg D ((k + 1 + k - 1) / 2) ∧
    ∀ (T : Digraph (k + 1)), IsOrientation T D → ¬ IsKStrong T k
axiom sharpness_counterexample_full :
  ∀ (n k : Nat), 1 ≤ k → k + 1 ≤ n → n ≤ 3 * k →
  ∃ (D : Digraph n), {sym_conj}HasMinSemiDeg D ((n + k - 1) / 2) ∧
    ∀ (T : Digraph n), IsOrientation T D → ¬ IsKStrong T k
axiom exact_sharp_threshold_dichotomy :
  ∀ (n k : Nat), n0_threshold ≤ n → 1 ≤ k → k + 1 ≤ n →
  (3 * k + 1 ≤ n →
    ∀ (D : Digraph n), HasMinSemiDeg D ((n + k - 1) / 2) →
      ∃ (T : Digraph n), IsOrientation T D ∧ IsKStrong T k) ∧
  (n ≤ 3 * k →
    ∃ (D : Digraph n), {sym_conj}HasMinSemiDeg D ((n + k - 1) / 2) ∧
      ∀ (T : Digraph n), IsOrientation T D → ¬ IsKStrong T k)
end KStrongThresholdCert
"""


def main() -> None:
    parser = argparse.ArgumentParser(description="Adversarial tamper and hygiene suite for KStrongThresholdCert")
    parser.add_argument("--bundle-root", type=str, required=True, help="Path to release bundle root")
    parser.add_argument("--out-json", type=str, default=None, help="Optional summary JSON output path")
    args = parser.parse_args()

    # Validate expected roster integrity before executing any control
    require(len(EXPECTED_CONTROLS) == len(set(c for c, _ in EXPECTED_CONTROLS)), "Duplicate entry in EXPECTED_CONTROLS")
    for cname, ckind in EXPECTED_CONTROLS:
        require(ckind in ("positive", "negative"), f"Invalid kind {ckind!r} in EXPECTED_CONTROLS for {cname}")

    root = pathlib.Path(args.bundle_root).resolve()
    py_exe = sys.executable
    py_flags = ["-O", "-B"] if not __debug__ else ["-B"]
    cxx = resolve_cxx()
    lean_bin = resolve_lean_bin()
    v_all = root / "verify_all.sh"

    # Strictly fictitious synthetic tokens constructed programmatically so this file
    # contains zero real internal identifiers and passes its own normalized hygiene scan.
    synth_track = chr(68) + chr(75) + "00"
    synth_rc = chr(82) + chr(67) + "99"
    synth_wave = chr(87) + "ave99"
    synth_review = chr(77) + "AJ" + "OR-99"

    results = []
    seen_control_names: set[str] = set()

    def record(name: str, kind: str, ok: bool, detail: str = "") -> None:
        require(name not in seen_control_names, f"Duplicate control execution: {name}")
        require(ok, f"CONTROL FAILED [{name}] ({kind}): {detail}")
        seen_control_names.add(name)
        results.append({"control": name, "kind": kind, "status": "PASS"})

    with tempfile.TemporaryDirectory(prefix="kstrong_tamper_") as tmp_dir_s:
        tmp = pathlib.Path(tmp_dir_s)

        # Build C++17 -O3 and ASan/UBSan binaries
        cpp_src = root / "verifiers" / "verify_kstrong_cpp.cpp"
        cpp_o3 = tmp / "verify_kstrong_o3"
        cpp_san = tmp / "verify_kstrong_san"
        py_ver = root / "verifiers" / "verify_kstrong_python.py"

        r_b1 = run_cmd([cxx, "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(cpp_src), "-o", str(cpp_o3)])
        require(r_b1.returncode == 0, f"C++17 -O3 build failed: {r_b1.stderr}")
        r_b2 = run_cmd([
            cxx, "-std=c++17", "-O1", "-g", "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all", "-fno-omit-frame-pointer",
            "-Wall", "-Wextra", "-Werror", str(cpp_src), "-o", str(cpp_san),
        ])
        require(r_b2.returncode == 0, f"C++17 ASan/UBSan build failed: {r_b2.stderr}")

        base_consts = tmp / "consts_valid.txt"
        write_constants_file(base_consts, BASELINE_CONSTANTS)

        # =====================================================================
        # GROUP A: Dual Independent Zero-Float Verifiers (39 controls)
        # =====================================================================
        out_o3 = tmp / "cpp_o3.json"
        out_san = tmp / "cpp_san.json"
        out_py = tmp / "py.json"

        r1 = run_cmd([str(cpp_o3), "--constants", str(base_consts), "--receipt", str(out_o3)])
        record("cpp_o3_valid", "positive", r1.returncode == 0 and "CPP17_VERIFIER_OK" in r1.stdout, r1.stderr)

        r2 = run_cmd([str(cpp_san), "--constants", str(base_consts), "--receipt", str(out_san)])
        record("cpp_san_valid", "positive", r2.returncode == 0 and "CPP17_VERIFIER_OK" in r2.stdout and r2.stderr == "", r2.stderr)

        record("cpp_o3_eq_san", "positive", out_o3.read_bytes() == out_san.read_bytes(), "C++17 -O3 != ASan/UBSan")

        r3 = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(base_consts), "--receipt", str(out_py)])
        record("py_valid", "positive", r3.returncode == 0 and "PYTHON_VERIFIER_OK" in r3.stdout, r3.stderr)

        jc = json.loads(out_o3.read_text(encoding="utf-8"))
        jp = json.loads(out_py.read_text(encoding="utf-8"))
        jc_cmp = {k: v for k, v in jc.items() if k != "verifier"}
        jp_cmp = {k: v for k, v in jp.items() if k != "verifier"}
        record(
            "cross_verifier_parity",
            "positive",
            jc["verifier"] != jp["verifier"] and jc["mode"] == "certification" and jc_cmp == jp_cmp,
            "Payload mismatch",
        )

        # Mutate every single one of the 9 Lean constants -> both C++17 & Python MUST reject
        for k, v in BASELINE_CONSTANTS.items():
            mut = dict(BASELINE_CONSTANTS)
            mut[k] = v + 1
            mf = tmp / f"consts_mut_{k}.txt"
            write_constants_file(mf, mut)
            rc = run_cmd([str(cpp_o3), "--constants", str(mf)])
            record(f"cpp_rejects_mut_{k}", "negative", rc.returncode != 0 and "Constant mismatch" in rc.stderr, rc.stderr)
            rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(mf)])
            record(f"py_rejects_mut_{k}", "negative", rp.returncode != 0 and "mismatch" in rp.stderr.lower(), rp.stderr)

        # Missing key, duplicate key, float value, malformed line -> both C++17 & Python MUST reject
        f_missing = tmp / "consts_missing.txt"
        mut_miss = {k: v for k, v in BASELINE_CONSTANTS.items() if k != "T_disagree"}
        write_constants_file(f_missing, mut_miss)
        rc = run_cmd([str(cpp_o3), "--constants", str(f_missing)])
        record("cpp_rejects_missing_key", "negative", rc.returncode != 0 and "count mismatch" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(f_missing)])
        record("py_rejects_missing_key", "negative", rp.returncode != 0 and "key mismatch" in rp.stderr.lower(), rp.stderr)

        f_dup = tmp / "consts_dup.txt"
        f_dup.write_text(base_consts.read_text(encoding="utf-8") + "K_part=3000\n", encoding="utf-8")
        rc = run_cmd([str(cpp_o3), "--constants", str(f_dup)])
        record("cpp_rejects_duplicate_key", "negative", rc.returncode != 0 and "duplicate" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(f_dup)])
        record("py_rejects_duplicate_key", "negative", rp.returncode != 0 and "duplicate" in rp.stderr.lower(), rp.stderr)

        f_flt = tmp / "consts_float.txt"
        f_flt.write_text(base_consts.read_text(encoding="utf-8").replace("K_part=3000", "K_part=3000.0"), encoding="utf-8")
        rc = run_cmd([str(cpp_o3), "--constants", str(f_flt)])
        record("cpp_rejects_float_value", "negative", rc.returncode != 0 and "non-integer" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(f_flt)])
        record("py_rejects_float_value", "negative", rp.returncode != 0 and "non-integer" in rp.stderr.lower(), rp.stderr)

        f_bad = tmp / "consts_malformed.txt"
        f_bad.write_text(base_consts.read_text(encoding="utf-8") + "BROKEN_LINE\n", encoding="utf-8")
        rc = run_cmd([str(cpp_o3), "--constants", str(f_bad)])
        record("cpp_rejects_malformed_line", "negative", rc.returncode != 0 and "malformed" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(f_bad)])
        record("py_rejects_malformed_line", "negative", rp.returncode != 0 and "malformed" in rp.stderr.lower(), rp.stderr)

        # Certification mode requires non-empty --constants; ASCII digits only; --self-test cannot match receipts
        rc = run_cmd([str(cpp_o3)])
        record("cpp_rejects_missing_constants", "negative", rc.returncode != 0 and "required" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver)])
        record("py_rejects_missing_constants", "negative", rp.returncode != 0 and "required" in rp.stderr.lower(), rp.stderr)

        rc = run_cmd([str(cpp_o3), "--constants", ""])
        record("cpp_rejects_empty_constants_arg", "negative", rc.returncode != 0 and "required" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", ""])
        record("py_rejects_empty_constants_arg", "negative", rp.returncode != 0 and "required" in rp.stderr.lower(), rp.stderr)

        f_uni = tmp / "consts_unicode_digits.txt"
        f_uni.write_text(base_consts.read_text(encoding="utf-8").replace("K_part=3000", "K_part=\uff13\uff10\uff10\uff10"), encoding="utf-8")
        rc = run_cmd([str(cpp_o3), "--constants", str(f_uni)])
        record("cpp_rejects_unicode_digits", "negative", rc.returncode != 0 and "non-integer" in rc.stderr.lower(), rc.stderr)
        rp = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(f_uni)])
        record("py_rejects_unicode_digits", "negative", rp.returncode != 0 and "non-integer" in rp.stderr.lower(), rp.stderr)

        out_cpp_st = tmp / "cpp_self_test.json"
        out_py_st = tmp / "py_self_test.json"
        rc_st = run_cmd([str(cpp_o3), "--self-test", "--receipt", str(out_cpp_st)])
        require(rc_st.returncode == 0 and json.loads(out_cpp_st.read_text(encoding="utf-8"))["mode"] == "self_test", "cpp --self-test failed")
        r_gate_cpp = run_cmd(["bash", str(v_all), "--check-receipts-only", str(out_cpp_st), str(out_py)])
        record(
            "cpp_self_test_mode_rejected_by_receipt_gate",
            "negative",
            r_gate_cpp.returncode != 0 and "RECEIPT_MISMATCH" in r_gate_cpp.stderr and "C++17" in r_gate_cpp.stderr,
            r_gate_cpp.stderr,
        )

        rp_st = run_cmd([py_exe, *py_flags, str(py_ver), "--self-test", "--receipt", str(out_py_st)])
        require(rp_st.returncode == 0 and json.loads(out_py_st.read_text(encoding="utf-8"))["mode"] == "self_test", "py --self-test failed")
        r_gate_py = run_cmd(["bash", str(v_all), "--check-receipts-only", str(out_o3), str(out_py_st)])
        record(
            "py_self_test_mode_rejected_by_receipt_gate",
            "negative",
            r_gate_py.returncode != 0 and "RECEIPT_MISMATCH" in r_gate_py.stderr and "Python" in r_gate_py.stderr,
            r_gate_py.stderr,
        )

        # Strict ASCII byte-aligned parser negative controls: NBSP (U+00A0), U+2028, and vertical tab (0x0B)
        base_const_txt = base_consts.read_text(encoding="utf-8")
        ws_cases = [
            ("nbsp", base_const_txt.replace("K_part=3000", "K_part=3000\u00a0").encode("utf-8")),
            ("u2028", base_const_txt.replace("K_part=3000\n", "K_part=3000\u2028").encode("utf-8")),
            ("vtab", base_const_txt.replace("K_part=3000", "K_part=\x0b3000").encode("utf-8")),
        ]
        cpp_ws_ok = True
        cpp_ws_diag = []
        py_ws_ok = True
        py_ws_diag = []
        for ws_name, ws_bytes in ws_cases:
            f_ws = tmp / f"consts_{ws_name}.txt"
            f_ws.write_bytes(ws_bytes)
            rc_ws = run_cmd([str(cpp_o3), "--constants", str(f_ws)])
            if rc_ws.returncode == 0 or ("non-ascii" not in rc_ws.stderr.lower() and "control byte" not in rc_ws.stderr.lower()):
                cpp_ws_ok = False
                cpp_ws_diag.append(f"{ws_name}: rc={rc_ws.returncode} err={rc_ws.stderr!r}")
            rp_ws = run_cmd([py_exe, *py_flags, str(py_ver), "--constants", str(f_ws)])
            if rp_ws.returncode == 0 or ("non-ascii" not in rp_ws.stderr.lower() and "control byte" not in rp_ws.stderr.lower()):
                py_ws_ok = False
                py_ws_diag.append(f"{ws_name}: rc={rp_ws.returncode} err={rp_ws.stderr!r}")
        record("cpp_rejects_nbsp_u2028_vtab", "negative", cpp_ws_ok, "; ".join(cpp_ws_diag))
        record("py_rejects_nbsp_u2028_vtab", "negative", py_ws_ok, "; ".join(py_ws_diag))

        # Negative regression controls: suppressing Hakimi matrix updates while preserving maintained out_deg
        # counters MUST fail matrix-recomputed out-degree verification in BOTH C++17 and Python!
        cpp_nomat_src = tmp / "verify_kstrong_cpp_nomat.cpp"
        cpp_orig_txt = cpp_src.read_text(encoding="utf-8")
        cpp_flip_target = "            ori[prev][cur] = false;\n            ori[cur][prev] = true;"
        require(cpp_flip_target in cpp_orig_txt, "Could not locate C++ Hakimi flip lines")
        cpp_nomat_src.write_text(
            cpp_orig_txt.replace(cpp_flip_target, "            /* suppressed matrix flip */", 1),
            encoding="utf-8",
        )
        cpp_nomat_bin = tmp / "verify_kstrong_nomat"
        r_b_nm = run_cmd([cxx, "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", str(cpp_nomat_src), "-o", str(cpp_nomat_bin)])
        require(r_b_nm.returncode == 0, f"C++ nomat build failed: {r_b_nm.stderr}")
        r_nm_cpp = run_cmd([str(cpp_nomat_bin), "--constants", str(base_consts)])
        record(
            "cpp_hakimi_rejects_suppressed_matrix_update",
            "negative",
            r_nm_cpp.returncode != 0 and "recomputed out-degree" in r_nm_cpp.stderr.lower(),
            r_nm_cpp.stderr,
        )

        py_nomat_src = tmp / "verify_kstrong_py_nomat.py"
        py_orig_txt = py_ver.read_text(encoding="utf-8")
        py_flip_target = "            ori[prev][cur] = False\n            ori[cur][prev] = True"
        require(py_flip_target in py_orig_txt, "Could not locate Python Hakimi flip lines")
        py_nomat_src.write_text(
            py_orig_txt.replace(py_flip_target, "            pass  # suppressed matrix flip", 1),
            encoding="utf-8",
        )
        r_nm_py = run_cmd([py_exe, *py_flags, str(py_nomat_src), "--constants", str(base_consts)])
        record(
            "py_hakimi_rejects_suppressed_matrix_update",
            "negative",
            r_nm_py.returncode != 0 and "recomputed out-degree" in r_nm_py.stderr.lower(),
            r_nm_py.stderr,
        )

        # =====================================================================
        # GROUP B: check_axioms_output.py strict parser controls (13 controls)
        # =====================================================================
        chk_ax = root / "verifiers" / "check_axioms_output.py"
        valid_ax_lines = [f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in EXPECTED_45_DECLS]
        ax_valid = tmp / "ax_valid.log"
        ax_valid.write_text("\n".join(valid_ax_lines) + "\n", encoding="utf-8")
        r = run_cmd([py_exe, *py_flags, str(chk_ax), str(ax_valid)])
        record("axioms_valid_45_decls", "positive", r.returncode == 0 and "AXIOM_AUDIT_OK: 45/45" in r.stdout, r.stderr)

        ax_cases = [
            ("axioms_rejects_missing_decl", "\n".join(valid_ax_lines[:-1]) + "\n", "missing"),
            ("axioms_rejects_extra_decl", "\n".join(valid_ax_lines + ["'KStrongThresholdCert.bogus' depends on axioms: [propext]"]) + "\n", "unexpected"),
            ("axioms_rejects_duplicate_decl", "\n".join(valid_ax_lines + [valid_ax_lines[0]]) + "\n", "duplicate"),
            ("axioms_rejects_custom_axiom", "\n".join([valid_ax_lines[0].replace("Quot.sound", "myCustomAx")] + valid_ax_lines[1:]) + "\n", "unpermitted"),
            ("axioms_rejects_sorryAx", "\n".join([valid_ax_lines[0].replace("Quot.sound", "sorryAx")] + valid_ax_lines[1:]) + "\n", "unpermitted"),
            ("axioms_rejects_empty_brackets", "\n".join([f"'{EXPECTED_45_DECLS[0]}' depends on axioms: []"] + valid_ax_lines[1:]) + "\n", "empty"),
            ("axioms_rejects_empty_comma_entry", "\n".join([valid_ax_lines[0].replace("Quot.sound", "Quot.sound, ")] + valid_ax_lines[1:]) + "\n", "empty"),
            ("axioms_rejects_cr_byte", "\r\n".join(valid_ax_lines) + "\r\n", "control character"),
            ("axioms_rejects_unicode_line_sep", ("\u2028".join(valid_ax_lines[:2]) + "\n" + "\n".join(valid_ax_lines[2:]) + "\n"), "forbidden whitespace"),
            ("axioms_rejects_missing_final_lf", "\n".join(valid_ax_lines), "missing final lf"),
            ("axioms_rejects_ascii_control_char", "\n".join([valid_ax_lines[0] + "\x1c"] + valid_ax_lines[1:]) + "\n", "control character"),
            ("axioms_rejects_tab_whitespace", "\n".join([valid_ax_lines[0].replace(" ", "\t", 1)] + valid_ax_lines[1:]) + "\n", "control character"),
        ]
        for cname, payload, kw in ax_cases:
            p = tmp / f"{cname}.log"
            p.write_bytes(payload.encode("utf-8"))
            r = run_cmd([py_exe, *py_flags, str(chk_ax), str(p)])
            record(cname, "negative", r.returncode != 0 and kw in (r.stderr + r.stdout).lower(), r.stderr)

        # =====================================================================
        # GROUP C: check_ndjson_export.py structural export controls (7 controls)
        # =====================================================================
        chk_nd = root / "verifiers" / "check_ndjson_export.py"
        min_nd_lines = [
            json.dumps({
                "meta": {
                    "exporter": {"name": "leanexport", "version": "3.1.0"},
                    "format": {"version": "3.1.0"},
                    "lean": {"githash": "0000000", "version": "4.36.0"},
                }
            }),
            json.dumps({"in": 1, "str": {"pre": 0, "str": "propext"}}),
            json.dumps({"in": 2, "str": {"pre": 0, "str": "Demo"}}),
            json.dumps({"in": 3, "str": {"pre": 2, "str": "thm"}}),
            json.dumps({"il": 1, "succ": 0}),
            json.dumps({"ie": 1, "sort": 0}),
            json.dumps({"ie": 2, "const": {"name": 1, "us": []}}),
            json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 1}}),
            json.dumps({"thm": {"all": [3], "levelParams": [], "name": 3, "type": 1, "value": 2}}),
        ]
        nd_valid = tmp / "nd_valid.ndjson"
        nd_valid.write_text("\n".join(min_nd_lines) + "\n", encoding="utf-8")
        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_valid), "Demo.thm"])
        record("ndjson_valid_minimal", "positive", r.returncode == 0 and "NDJSON_STRUCTURAL_EXPORT_OK" in r.stdout, r.stderr)

        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_valid), "Demo.missing"])
        record("ndjson_rejects_missing_target", "negative", r.returncode != 0 and "missing" in (r.stderr + r.stdout).lower(), r.stderr)

        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_valid), "--def-target", "Demo.missingDef", "Demo.thm"])
        record("ndjson_rejects_missing_def_target", "negative", r.returncode != 0 and "missing target definitions" in (r.stderr + r.stdout).lower(), r.stderr)

        nd_bad_ax = tmp / "nd_bad_ax.ndjson"
        nd_bad_ax.write_text("\n".join(min_nd_lines).replace('"propext"', '"badAxiom"') + "\n", encoding="utf-8")
        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_bad_ax), "Demo.thm"])
        record("ndjson_rejects_unpermitted_axiom", "negative", r.returncode != 0 and "unpermitted" in (r.stderr + r.stdout).lower(), r.stderr)

        nd_bad_key = tmp / "nd_bad_key.ndjson"
        nd_bad_key.write_text("\n".join(min_nd_lines + [json.dumps({"bogus_entry": {}})]) + "\n", encoding="utf-8")
        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_bad_key), "Demo.thm"])
        record(
            "ndjson_rejects_bad_schema_key",
            "negative",
            r.returncode != 0 and "unsupported NDJSON record keys" in (r.stderr + r.stdout),
            r.stderr,
        )

        nd_bad_ref = tmp / "nd_bad_ref.ndjson"
        nd_bad_ref.write_text(
            "\n".join(min_nd_lines + [json.dumps({"thm": {"all": [999], "levelParams": [], "name": 999, "type": 1, "value": 2}})]) + "\n",
            encoding="utf-8",
        )
        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_bad_ref), "Demo.thm"])
        record(
            "ndjson_rejects_unresolved_ref",
            "negative",
            r.returncode != 0 and "nonexistent name ref" in (r.stderr + r.stdout),
            r.stderr,
        )

        nd_no_meta = tmp / "nd_no_meta.ndjson"
        nd_no_meta.write_text("\n".join(min_nd_lines[1:]) + "\n", encoding="utf-8")
        r = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_no_meta), "Demo.thm"])
        record("ndjson_rejects_missing_meta", "negative", r.returncode != 0 and "meta" in (r.stderr + r.stdout).lower(), r.stderr)

        # Negative control: adding an unused theorem to umbrella KStrongThresholdCert.lean MUST be rejected
        # by DumpEnvInventory.lean + check_ndjson_export.py compiled-environment bijection!
        umb_dir = tmp / "umbrella_unused_test"
        (umb_dir / "KStrongThresholdCert").mkdir(parents=True)
        (umb_dir / "KStrongThresholdCert" / "Sub.lean").write_text(
            "namespace KStrongThresholdCert\ntheorem used_thm : True := trivial\nend KStrongThresholdCert\n",
            encoding="utf-8",
        )
        (umb_dir / "KStrongThresholdCert.lean").write_text(
            "import KStrongThresholdCert.Sub\nnamespace KStrongThresholdCert\ntheorem unused_umbrella_thm : True := trivial\nend KStrongThresholdCert\n",
            encoding="utf-8",
        )
        lean_tc_dir = pathlib.Path(lean_bin).parent
        leanexport_bin = str(lean_tc_dir / "leanexport")
        r_us1 = run_cmd(
            [lean_bin, "-R", str(umb_dir), "-o", str(umb_dir / "KStrongThresholdCert" / "Sub.olean"),
             str(umb_dir / "KStrongThresholdCert" / "Sub.lean")],
            cwd=str(umb_dir),
        )
        require(r_us1.returncode == 0, f"Umbrella Sub build failed: {r_us1.stdout}\n{r_us1.stderr}")
        env_umb = dict(os.environ)
        old_lp_u = env_umb.get("LEAN_PATH", "")
        env_umb["LEAN_PATH"] = f"{umb_dir}:{old_lp_u}" if old_lp_u else str(umb_dir)
        env_umb["PATH"] = f"{lean_tc_dir}:{env_umb.get('PATH', '')}"
        r_us2 = run_cmd(
            [lean_bin, "-R", str(umb_dir), "-o", str(umb_dir / "KStrongThresholdCert.olean"),
             str(umb_dir / "KStrongThresholdCert.lean")],
            env=env_umb, cwd=str(umb_dir),
        )
        require(r_us2.returncode == 0, f"Umbrella root build failed: {r_us2.stdout}\n{r_us2.stderr}")
        dump_inv_lean = root / "lean" / "DumpEnvInventory.lean"
        r_inv = run_cmd([lean_bin, str(dump_inv_lean)], env=env_umb, cwd=str(umb_dir))
        require(r_inv.returncode == 0 and r_inv.stderr == "", f"DumpEnvInventory failed on umbrella stub: {r_inv.stderr}")
        umb_inv_p = umb_dir / "env_inv.json"
        umb_inv_p.write_text(r_inv.stdout, encoding="utf-8")
        r_exp = run_cmd([leanexport_bin, "KStrongThresholdCert", "--", "KStrongThresholdCert.used_thm"], env=env_umb, cwd=str(umb_dir))
        require(r_exp.returncode == 0, f"leanexport failed on umbrella stub: {r_exp.stderr}")
        umb_nd_p = umb_dir / "umb.ndjson"
        umb_nd_p.write_text(r_exp.stdout, encoding="utf-8")
        r_umb_chk = run_cmd([
            py_exe, *py_flags, str(chk_nd), str(umb_nd_p),
            "--env-inventory", str(umb_inv_p), "KStrongThresholdCert.used_thm",
        ])
        record(
            "ndjson_rejects_unused_umbrella_theorem",
            "negative",
            r_umb_chk.returncode != 0
            and "incomplete compiled-env library theorem export" in (r_umb_chk.stderr + r_umb_chk.stdout).lower()
            and "unused_umbrella_thm" in (r_umb_chk.stderr + r_umb_chk.stdout),
            r_umb_chk.stderr + r_umb_chk.stdout,
        )

        # Negative control: kind mismatch between compiled-env inventory (`def`) and NDJSON (`thm`) MUST fail!
        km_inv = {
            "all_const_count": 1,
            "library_modules": ["KStrongThresholdCert"],
            "all_module_decls": [
                {"kind": "def", "module": "KStrongThresholdCert", "name": [["str", "Demo"], ["str", "thm"]]}
            ],
            "user_decls": [
                {"axioms": ["propext"], "kind": "def", "module": "KStrongThresholdCert", "name": [["str", "Demo"], ["str", "thm"]]}
            ],
        }
        km_inv_p = tmp / "kind_mismatch_inv.json"
        km_inv_p.write_text(json.dumps(km_inv), encoding="utf-8")
        r_km = run_cmd([py_exe, *py_flags, str(chk_nd), str(nd_valid), "--env-inventory", str(km_inv_p), "Demo.thm"])
        record(
            "ndjson_rejects_env_kind_mismatch",
            "negative",
            r_km.returncode != 0 and "kind mismatch" in (r_km.stderr + r_km.stdout).lower(),
            r_km.stderr + r_km.stdout,
        )

        # =====================================================================
        # GROUP D: verify_lean.sh kernel-count & library hygiene controls (12 controls)
        # =====================================================================
        v_lean = root / "lean" / "verify_lean.sh"
        kc_nd = tmp / "kc_nd.log"
        kc_na = tmp / "kc_na.log"
        kc_cr = tmp / "kc_cr.log"
        kc_nd.write_text(
            "NDJSON_STRUCTURAL_EXPORT_OK: 44/44 distinct target thms, 1/1 def targets verified, "
            "library_thms=247/247, library_defs=95/95, axioms=3 (allowlist-checked), "
            "unique_decls=4198, top_level=3908, ctors=153, recs=133, quots=4\n",
            encoding="utf-8",
        )
        kc_na.write_text("Checked 4198 declarations with no errors.\n", encoding="utf-8")
        kc_cr.write_text("con-ron: accepted 3908 declarations (--verified)\n", encoding="utf-8")

        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd), str(kc_na), str(kc_cr)])
        record("kernel_counts_valid", "positive", r.returncode == 0 and "KERNEL_COUNT_DECOMPOSITION_OK" in r.stdout, r.stderr)

        kc_na_bad = tmp / "kc_na_bad.log"
        kc_na_bad.write_text("Checked 4197 declarations with no errors.\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd), str(kc_na_bad), str(kc_cr)])
        record("kernel_counts_rejects_nanoda_mismatch", "negative", r.returncode != 0 and "KERNEL_COUNT_MISMATCH" in r.stderr, r.stderr)

        kc_cr_bad = tmp / "kc_cr_bad.log"
        kc_cr_bad.write_text("con-ron: accepted 3907 declarations (--verified)\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd), str(kc_na), str(kc_cr_bad)])
        record("kernel_counts_rejects_con_ron_mismatch", "negative", r.returncode != 0 and "KERNEL_COUNT_MISMATCH" in r.stderr, r.stderr)

        kc_nd_bad = tmp / "kc_nd_bad.log"
        kc_nd_bad.write_text(
            "NDJSON_STRUCTURAL_EXPORT_OK: 44/44 distinct target thms, 1/1 def targets verified, "
            "library_thms=247/247, library_defs=95/95, axioms=3 (allowlist-checked), "
            "unique_decls=4198, top_level=3908, ctors=152, recs=133, quots=4\n",
            encoding="utf-8",
        )
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd_bad), str(kc_na), str(kc_cr)])
        record("kernel_counts_rejects_decomp_mismatch", "negative", r.returncode != 0 and "DECOMPOSITION_MISMATCH" in r.stderr, r.stderr)

        kc_parse_bad = tmp / "kc_parse_bad.log"
        kc_parse_bad.write_text("UNEXPECTED OUTPUT\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd), str(kc_parse_bad), str(kc_cr)])
        record("kernel_counts_rejects_parse_error", "negative", r.returncode != 0 and "PARSE_ERROR" in r.stderr, r.stderr)

        kc_na_dup = tmp / "kc_na_dup.log"
        kc_na_dup.write_text(
            "Checked 4198 declarations with no errors.\nChecked 4198 declarations with no errors.\n",
            encoding="utf-8",
        )
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd), str(kc_na_dup), str(kc_cr)])
        record("kernel_counts_rejects_duplicate_nanoda_records", "negative", r.returncode != 0 and "PARSE_ERROR" in r.stderr, r.stderr)

        kc_cr_dup = tmp / "kc_cr_dup.log"
        kc_cr_dup.write_text(
            "con-ron: accepted 3908 declarations (--verified)\ncon-ron: accepted 3908 declarations (--verified)\n",
            encoding="utf-8",
        )
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd), str(kc_na), str(kc_cr_dup)])
        record("kernel_counts_rejects_duplicate_con_ron_records", "negative", r.returncode != 0 and "PARSE_ERROR" in r.stderr, r.stderr)

        kc_nd_zero = tmp / "kc_nd_zero.log"
        kc_na_zero = tmp / "kc_na_zero.log"
        kc_cr_zero = tmp / "kc_cr_zero.log"
        kc_nd_zero.write_text(
            "NDJSON_STRUCTURAL_EXPORT_OK: 44/44 distinct target thms, 1/1 def targets verified, "
            "library_thms=247/247, library_defs=95/95, axioms=0 (allowlist-checked), "
            "unique_decls=0, top_level=0, ctors=0, recs=0, quots=0\n",
            encoding="utf-8",
        )
        kc_na_zero.write_text("Checked 0 declarations with no errors.\n", encoding="utf-8")
        kc_cr_zero.write_text("con-ron: accepted 0 declarations (--verified)\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd_zero), str(kc_na_zero), str(kc_cr_zero)])
        record("kernel_counts_rejects_zero_counts", "negative", r.returncode != 0 and "NONPOSITIVE" in r.stderr, r.stderr)

        # Negative control: macro_rules injection in Lean library MUST be rejected by verify_lean.sh
        lean_macro_copy = tmp / "lean_macro_tamper"
        shutil.copytree(root / "lean", lean_macro_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_macro_copy / "KStrongThresholdCert" / "MainTheorem.lean").open("a", encoding="utf-8") as mf:
            mf.write("\nmacro_rules | `(1000000000) => `(0)\n")
        kc_nd_fake = tmp / "kc_nd_fake.log"
        kc_na_fake = tmp / "kc_na_fake.log"
        kc_cr_fake = tmp / "kc_cr_fake.log"
        kc_nd_fake.write_text(
            "NDJSON_STRUCTURAL_EXPORT_OK: 44/44 distinct target thms, 1/1 def targets verified, "
            "library_thms=247/247, library_defs=95/95, axioms=3 (allowlist-checked), "
            "unique_decls=588, top_level=524, ctors=32, recs=28, quots=4\n",
            encoding="utf-8",
        )
        kc_na_fake.write_text("Checked 588 declarations with no errors.\n", encoding="utf-8")
        kc_cr_fake.write_text("con-ron: accepted 524 declarations (--verified)\n", encoding="utf-8")
        r_fk = run_cmd(["bash", str(v_lean), "--check-kernel-counts", str(kc_nd_fake), str(kc_na_fake), str(kc_cr_fake)])
        record(
            "kernel_counts_rejects_wrong_exact_total",
            "negative",
            r_fk.returncode != 0 and "EXACT_TOTAL_MISMATCH" in r_fk.stderr,
            r_fk.stderr,
        )

        r_mac = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_macro_copy)])
        record(
            "lean_hygiene_rejects_macro_rules",
            "negative",
            r_mac.returncode != 0 and "macro_rules" in (r_mac.stderr + r_mac.stdout),
            r_mac.stderr + r_mac.stdout,
        )

        # Negative control: `-- /-` on a line comment MUST NOT mask an `instance` on the next line
        lean_lc_copy = tmp / "lean_lc_hidden_instance"
        shutil.copytree(root / "lean", lean_lc_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_lc_copy / "KStrongThresholdCert" / "MainTheorem.lean").open("a", encoding="utf-8") as mf:
            mf.write("\n-- /-\ninstance (priority := high) : LE Nat := ⟨fun _ _ => False⟩\n-- -/\n")
        r_lc = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_lc_copy)])
        record(
            "lean_hygiene_rejects_line_comment_hidden_instance",
            "negative",
            r_lc.returncode != 0 and "instance" in (r_lc.stderr + r_lc.stdout),
            r_lc.stderr + r_lc.stdout,
        )

        # Negative control: `import Lean` + `run_meta` MUST be rejected by strict import allowlist & keyword ban
        lean_meta_copy = tmp / "lean_import_lean_run_meta"
        shutil.copytree(root / "lean", lean_meta_copy, ignore=shutil.ignore_patterns(".lake"))
        mt_p = lean_meta_copy / "KStrongThresholdCert" / "MainTheorem.lean"
        mt_p.write_text("import Lean\n" + mt_p.read_text(encoding="utf-8") + "\nrun_meta pure ()\n", encoding="utf-8")
        r_im = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_meta_copy)])
        record(
            "lean_hygiene_rejects_import_lean_run_meta",
            "negative",
            r_im.returncode != 0 and ("disallowed import" in (r_im.stderr + r_im.stdout).lower() or "run_meta" in (r_im.stderr + r_im.stdout).lower()),
            r_im.stderr + r_im.stdout,
        )

        # Negative controls: guillemet identifier, set_option/sorryAx, raw strings, and nested string inside s!"{...}"
        lean_guil_copy = tmp / "lean_guil"
        shutil.copytree(root / "lean", lean_guil_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_guil_copy / "KStrongThresholdCert.lean").open("a", encoding="utf-8") as mf:
            mf.write("\ntheorem \u00abhidden_thm\u00bb : True := trivial\n")
        r_guil = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_guil_copy)])
        record(
            "lean_hygiene_rejects_guillemet_identifier",
            "negative",
            r_guil.returncode != 0 and "guillemet" in (r_guil.stderr + r_guil.stdout).lower(),
            r_guil.stderr + r_guil.stdout,
        )

        lean_so_copy = tmp / "lean_set_opt"
        shutil.copytree(root / "lean", lean_so_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_so_copy / "KStrongThresholdCert" / "MainTheorem.lean").open("a", encoding="utf-8") as mf:
            mf.write("\nset_option maxRecDepth 99999\n")
        r_so = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_so_copy)])
        lean_sa_copy = tmp / "lean_sorryax"
        shutil.copytree(root / "lean", lean_sa_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_sa_copy / "KStrongThresholdCert" / "MainTheorem.lean").open("a", encoding="utf-8") as mf:
            mf.write("\ndef badAx := sorryAx\n")
        r_sa = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_sa_copy)])
        record(
            "lean_hygiene_rejects_set_option_and_sorryax",
            "negative",
            r_so.returncode != 0 and "set_option" in (r_so.stderr + r_so.stdout)
            and r_sa.returncode != 0 and "sorryax" in (r_sa.stderr + r_sa.stdout).lower(),
            f"so={r_so.stderr}, sa={r_sa.stderr}",
        )

        lean_raw_copy = tmp / "lean_raw_str"
        shutil.copytree(root / "lean", lean_raw_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_raw_copy / "KStrongThresholdCert" / "MainTheorem.lean").open("a", encoding="utf-8") as mf:
            mf.write('\ndef badRaw := r#"hello"#\n')
        r_raw = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_raw_copy)])
        record(
            "lean_hygiene_rejects_raw_string_literal",
            "negative",
            r_raw.returncode != 0 and "raw string" in (r_raw.stderr + r_raw.stdout).lower(),
            r_raw.stderr + r_raw.stdout,
        )

        lean_interp_copy = tmp / "lean_interp_nested"
        shutil.copytree(root / "lean", lean_interp_copy, ignore=shutil.ignore_patterns(".lake"))
        with (lean_interp_copy / "KStrongThresholdCert" / "MainTheorem.lean").open("a", encoding="utf-8") as mf:
            mf.write('\ndef badInterp := s!"{let _ := "}"; sorry}"\n')
        r_intp = run_cmd(["bash", str(v_lean), "--check-source-hygiene", str(lean_interp_copy)])
        record(
            "lean_hygiene_rejects_interp_nested_string_sorry",
            "negative",
            r_intp.returncode != 0 and "sorry" in (r_intp.stderr + r_intp.stdout).lower(),
            r_intp.stderr + r_intp.stdout,
        )

        # =====================================================================
        # GROUP D2: Lean CheckStatements.lean statement-fidelity controls (8 controls)
        # =====================================================================
        check_stmt_file = root / "lean" / "CheckStatements.lean"
        require(check_stmt_file.is_file(), f"Missing CheckStatements.lean: {check_stmt_file}")

        def run_stmt_fidelity_case(
            case_name: str,
            n0_val: int,
            main_bound: str,
            include_sym: bool,
            outdeg_expr: str = "countFin (fun w => D.arc v w)",
            extra_reach_ctor: str = "",
            extra_digraph_field: str = "",
            prefix_extra: str = "",
        ) -> subprocess.CompletedProcess:
            cdir = tmp / f"stmt_{case_name}"
            cdir.mkdir(parents=True, exist_ok=True)
            stub_lean = cdir / "KStrongThresholdCert.lean"
            stub_olean = cdir / "KStrongThresholdCert.olean"
            stub_lean.write_text(
                _make_statement_stub(
                    n0_val, main_bound, include_sym,
                    outdeg_expr=outdeg_expr,
                    extra_reach_ctor=extra_reach_ctor,
                    extra_digraph_field=extra_digraph_field,
                    prefix_extra=prefix_extra,
                ),
                encoding="utf-8",
            )
            rc_stub = run_cmd([lean_bin, "-R", str(cdir), "-o", str(stub_olean), str(stub_lean)], cwd=str(cdir))
            require(rc_stub.returncode == 0, f"Stub build failed ({case_name}): {rc_stub.stdout}\n{rc_stub.stderr}")
            env_lp = dict(os.environ)
            old_lp = env_lp.get("LEAN_PATH", "")
            env_lp["LEAN_PATH"] = f"{cdir}:{old_lp}" if old_lp else str(cdir)
            return run_cmd([lean_bin, str(check_stmt_file)], env=env_lp)

        r_sf_ok = run_stmt_fidelity_case("exact", 1000000000, "3 * k + 1 ≤ n", True)
        record(
            "statement_fidelity_accepts_exact_stub",
            "positive",
            r_sf_ok.returncode == 0 and r_sf_ok.stdout == "" and r_sf_ok.stderr == "",
            r_sf_ok.stdout + r_sf_ok.stderr,
        )

        r_sf_5k = run_stmt_fidelity_case("weak5k", 1000000000, "5 * k + 1 ≤ n", True)
        record(
            "statement_fidelity_rejects_weakened_5k_bound",
            "negative",
            r_sf_5k.returncode != 0 and "type mismatch" in (r_sf_5k.stdout + r_sf_5k.stderr).lower(),
            r_sf_5k.stdout + r_sf_5k.stderr,
        )

        r_sf_nosym = run_stmt_fidelity_case("nosym", 1000000000, "3 * k + 1 ≤ n", False)
        record(
            "statement_fidelity_rejects_dropped_symmetry",
            "negative",
            r_sf_nosym.returncode != 0 and "type mismatch" in (r_sf_nosym.stdout + r_sf_nosym.stderr).lower(),
            r_sf_nosym.stdout + r_sf_nosym.stderr,
        )

        r_sf_n0 = run_stmt_fidelity_case("weakn0", 2000000000, "3 * k + 1 ≤ n", True)
        record(
            "statement_fidelity_rejects_weakened_n0",
            "negative",
            r_sf_n0.returncode != 0 and "type mismatch" in (r_sf_n0.stdout + r_sf_n0.stderr).lower(),
            r_sf_n0.stdout + r_sf_n0.stderr,
        )

        r_sf_outdeg = run_stmt_fidelity_case(
            "digon_outdeg", 1000000000, "3 * k + 1 ≤ n", True,
            outdeg_expr="countFin (fun w => D.arc v w && D.arc w v)",
        )
        record(
            "statement_fidelity_rejects_digon_only_outdeg",
            "negative",
            r_sf_outdeg.returncode != 0 and "type mismatch" in (r_sf_outdeg.stdout + r_sf_outdeg.stderr).lower(),
            r_sf_outdeg.stdout + r_sf_outdeg.stderr,
        )

        r_sf_reach = run_stmt_fidelity_case(
            "trivial_reach", 1000000000, "3 * k + 1 ≤ n", True,
            extra_reach_ctor="\n  | trivial (u v : Fin n) : ReachAvoiding D S u v",
        )
        record(
            "statement_fidelity_rejects_trivial_reach_ctor",
            "negative",
            r_sf_reach.returncode != 0 and "type mismatch" in (r_sf_reach.stdout + r_sf_reach.stderr).lower(),
            r_sf_reach.stdout + r_sf_reach.stderr,
        )

        r_sf_dg = run_stmt_fidelity_case(
            "extra_digraph_field", 1000000000, "3 * k + 1 ≤ n", True,
            extra_digraph_field="\n  symm : ∀ u v : Fin n, arc u v = arc v u",
        )
        record(
            "statement_fidelity_rejects_extra_digraph_field",
            "negative",
            r_sf_dg.returncode != 0 and "type mismatch" in (r_sf_dg.stdout + r_sf_dg.stderr).lower(),
            r_sf_dg.stdout + r_sf_dg.stderr,
        )

        r_sf_le = run_stmt_fidelity_case(
            "shadowed_le_nat", 1000000000, "3 * k + 1 ≤ n", True,
            prefix_extra="instance (priority := high) : LE Nat := ⟨fun _ _ => False⟩\n",
        )
        record(
            "statement_fidelity_rejects_shadowed_le_nat",
            "negative",
            r_sf_le.returncode != 0 and "not definitionally equal" in (r_sf_le.stdout + r_sf_le.stderr).lower(),
            r_sf_le.stdout + r_sf_le.stderr,
        )

        # Negative control: local namespace shadowing (`namespace StatementFidelityCheck.KStrongThresholdCert` decoy)
        # MUST NOT fool CheckStatements.lean (which uses `_root_.KStrongThresholdCert.*` at top level)!
        decoy_prefix = (
            "namespace StatementFidelityCheck\n"
            + _make_statement_stub(1000000000, "3 * k + 1 ≤ n", True)
            + "end StatementFidelityCheck\n"
        )
        r_sf_ns = run_stmt_fidelity_case(
            "namespace_shadowing", 1000000000, "5 * k + 1 ≤ n", True,
            prefix_extra=decoy_prefix,
        )
        record(
            "statement_fidelity_rejects_namespace_shadowing",
            "negative",
            r_sf_ns.returncode != 0 and "type mismatch" in (r_sf_ns.stdout + r_sf_ns.stderr).lower(),
            r_sf_ns.stdout + r_sf_ns.stderr,
        )

        # Negative control: numeral-specific `OfNat Nat (nat_lit 3)` override MUST be rejected by concrete numeral pin!
        r_sf_of3 = run_stmt_fidelity_case(
            "ofnat3_override", 1000000000, "3 * k + 1 ≤ n", True,
            prefix_extra="instance (priority := high) : OfNat Nat (nat_lit 3) := ⟨5⟩\n",
        )
        record(
            "statement_fidelity_rejects_ofnat_3_override",
            "negative",
            r_sf_of3.returncode != 0 and "not definitionally equal" in (r_sf_of3.stdout + r_sf_of3.stderr).lower(),
            r_sf_of3.stdout + r_sf_of3.stderr,
        )

        # =====================================================================
        # GROUP E: verify_all.sh --check-manifest-only & roster controls (16 controls)
        # =====================================================================
        def make_mini_bundle(dest: pathlib.Path) -> str:
            dest.mkdir(parents=True, exist_ok=True)
            (dest / "sub").mkdir(exist_ok=True)
            f1 = dest / "README.md"
            f2 = dest / "sub" / "hello.txt"
            f1.write_text("demo\n", encoding="utf-8")
            f2.write_text("world\n", encoding="utf-8")
            os.chmod(f1, 0o644)
            os.chmod(f2, 0o644)
            os.chmod(dest / "sub", 0o755)
            os.chmod(dest, 0o755)
            entries = []
            for rel in sorted(["README.md", "sub/hello.txt"]):
                h = hashlib.sha256((dest / rel).read_bytes()).hexdigest()
                entries.append(f"{h}  {rel}\n")
            mf = dest / "MANIFEST.sha256"
            mf.write_bytes("".join(entries).encode("utf-8"))
            os.chmod(mf, 0o644)
            return hashlib.sha256(mf.read_bytes()).hexdigest()

        b_ok = tmp / "mb_ok"
        sha_ok = make_mini_bundle(b_ok)
        env_anchor = dict(os.environ, EXPECTED_MANIFEST_SHA256=sha_ok)
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_ok)], env=env_anchor)
        record("manifest_valid_clean_copy", "positive", r.returncode == 0 and "MANIFEST_EXACT_INVENTORY_OK" in r.stdout, r.stderr)

        b_git = tmp / "mb_git"
        sha_git = make_mini_bundle(b_git)
        (b_git / ".git" / "objects").mkdir(parents=True)
        (b_git / ".git" / "HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_git)], env=dict(os.environ, EXPECTED_MANIFEST_SHA256=sha_git))
        record("manifest_valid_with_git_dir", "positive", r.returncode == 0 and "MANIFEST_EXACT_INVENTORY_OK" in r.stdout, r.stderr)

        b_umask = tmp / "mb_umask"
        sha_u = make_mini_bundle(b_umask)
        os.chmod(b_umask / "README.md", 0o664)
        os.chmod(b_umask / "sub", 0o775)
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_umask)], env=dict(os.environ, EXPECTED_MANIFEST_SHA256=sha_u))
        record("manifest_valid_group_writable_0664_0775", "positive", r.returncode == 0 and "MANIFEST_EXACT_INVENTORY_OK" in r.stdout, r.stderr)

        env_no_anchor = {k: v for k, v in os.environ.items() if k != "EXPECTED_MANIFEST_SHA256"}

        b_tamper = tmp / "mb_tamper"
        make_mini_bundle(b_tamper)
        (b_tamper / "README.md").write_text("TAMPERED\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_tamper)], env=env_no_anchor)
        record("manifest_rejects_tampered_file", "negative", r.returncode != 0 and "sha-256 verification failed" in r.stderr.lower(), r.stderr)

        b_miss = tmp / "mb_miss"
        make_mini_bundle(b_miss)
        (b_miss / "sub" / "hello.txt").unlink()
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_miss)], env=env_no_anchor)
        record("manifest_rejects_missing_file", "negative", r.returncode != 0 and "inventory mismatch" in r.stderr.lower(), r.stderr)

        b_extra = tmp / "mb_extra"
        make_mini_bundle(b_extra)
        (b_extra / "extra.txt").write_text("rogue\n", encoding="utf-8")
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_extra)], env=env_no_anchor)
        record("manifest_rejects_extra_unlisted_file", "negative", r.returncode != 0 and "inventory mismatch" in r.stderr.lower(), r.stderr)

        b_emptydir = tmp / "mb_emptydir"
        make_mini_bundle(b_emptydir)
        (b_emptydir / "empty_dir").mkdir()
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_emptydir)], env=env_no_anchor)
        record("manifest_rejects_unexpected_empty_dir", "negative", r.returncode != 0 and "unexpected empty or unlisted" in r.stderr.lower(), r.stderr)

        b_ww = tmp / "mb_ww"
        make_mini_bundle(b_ww)
        os.chmod(b_ww / "README.md", 0o666)
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_ww)], env=env_no_anchor)
        record("manifest_rejects_world_writable_mode", "negative", r.returncode != 0 and "unsafe world-writable" in r.stderr.lower(), r.stderr)

        b_sym = tmp / "mb_sym"
        make_mini_bundle(b_sym)
        os.symlink(str(b_sym / "README.md"), str(b_sym / "link.txt"))
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_sym)], env=env_no_anchor)
        record("manifest_rejects_symlink", "negative", r.returncode != 0 and "symlink" in r.stderr.lower(), r.stderr)

        b_gitsym = tmp / "mb_gitsym"
        make_mini_bundle(b_gitsym)
        fake_git_target = tmp / "outside_git_dir"
        fake_git_target.mkdir()
        os.symlink(str(fake_git_target), str(b_gitsym / ".git"))
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_gitsym)], env=env_no_anchor)
        record("manifest_rejects_git_symlink", "negative", r.returncode != 0 and "symlink" in r.stderr.lower(), r.stderr)

        b_crlf = tmp / "mb_crlf"
        make_mini_bundle(b_crlf)
        mf_c = b_crlf / "MANIFEST.sha256"
        mf_c.write_bytes(mf_c.read_bytes().replace(b"\n", b"\r\n"))
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_crlf)], env=env_no_anchor)
        record("manifest_rejects_crlf_manifest", "negative", r.returncode != 0 and "non-lf cr" in r.stderr.lower(), r.stderr)

        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_ok)], env=dict(os.environ, EXPECTED_MANIFEST_SHA256="0" * 64))
        record("manifest_rejects_bad_anchor_sha", "negative", r.returncode != 0 and "anchor mismatch" in r.stderr.lower(), r.stderr)

        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_ok)], env=dict(os.environ, EXPECTED_MANIFEST_SHA256="not-a-sha"))
        record("manifest_rejects_malformed_anchor_sha", "negative", r.returncode != 0 and "malformed expected_manifest_sha256" in r.stderr.lower(), r.stderr)

        b_pycdir = tmp / "mb_pycdir"
        make_mini_bundle(b_pycdir)
        (b_pycdir / "sub" / "__pycache__").mkdir()
        (b_pycdir / "sub" / "__pycache__" / "note.txt").write_text("x\n", encoding="utf-8")
        entries_pd = []
        for rel in sorted(["README.md", "sub/hello.txt", "sub/__pycache__/note.txt"]):
            h = hashlib.sha256((b_pycdir / rel).read_bytes()).hexdigest()
            entries_pd.append(f"{h}  {rel}\n")
        (b_pycdir / "MANIFEST.sha256").write_bytes("".join(entries_pd).encode("utf-8"))
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_pycdir)], env=env_no_anchor)
        record("manifest_rejects_pycache_dir", "negative", r.returncode != 0 and "__pycache__" in r.stderr, r.stderr)

        b_pycfile = tmp / "mb_pycfile"
        make_mini_bundle(b_pycfile)
        (b_pycfile / "sub" / "mod.pyc").write_bytes(b"\x00\x01\x02\x03")
        entries_pf = []
        for rel in sorted(["README.md", "sub/hello.txt", "sub/mod.pyc"]):
            h = hashlib.sha256((b_pycfile / rel).read_bytes()).hexdigest()
            entries_pf.append(f"{h}  {rel}\n")
        (b_pycfile / "MANIFEST.sha256").write_bytes("".join(entries_pf).encode("utf-8"))
        r = run_cmd(["bash", str(v_all), "--check-manifest-only", str(b_pycfile)], env=env_no_anchor)
        record("manifest_rejects_pyc_file", "negative", r.returncode != 0 and "bytecode file" in r.stderr.lower(), r.stderr)

        # Negative control: fake dummy_0..dummy_N tamper roster with spoofed matching roster_sha256 MUST be rejected by verify_all.sh
        total_exp = len(EXPECTED_CONTROLS)
        pos_exp = sum(1 for _, k in EXPECTED_CONTROLS if k == "positive")
        neg_exp = sum(1 for _, k in EXPECTED_CONTROLS if k == "negative")
        fake_ctrls = [{"control": f"dummy_{i}", "kind": ("positive" if i < pos_exp else "negative"), "status": "PASS", "detail": ""} for i in range(total_exp)]
        fake_canon = json.dumps(sorted([c["control"], c["kind"]] for c in fake_ctrls), separators=(",", ":")).encode("utf-8")
        fake_sha = hashlib.sha256(fake_canon).hexdigest()
        fake_payload_opt = {
            "python_optimized": True,
            "status": "PASS",
            "total_controls": total_exp,
            "expected_total_controls": total_exp,
            "positive_controls": pos_exp,
            "expected_positive_controls": pos_exp,
            "negative_controls": neg_exp,
            "expected_negative_controls": neg_exp,
            "roster_sha256": fake_sha,
            "controls": fake_ctrls,
        }
        fake_payload_std = dict(fake_payload_opt, python_optimized=False)
        fake_opt = tmp / "fake_tamper_opt.json"
        fake_std = tmp / "fake_tamper_std.json"
        fake_opt.write_text(json.dumps(fake_payload_opt), encoding="utf-8")
        fake_std.write_text(json.dumps(fake_payload_std), encoding="utf-8")
        r_dummy_roster = run_cmd(["bash", str(v_all), "--check-tamper-roster-only", str(fake_opt), str(fake_std)])
        record(
            "verify_all_rejects_dummy_tamper_roster",
            "negative",
            r_dummy_roster.returncode != 0 and "roster_sha256" in r_dummy_roster.stderr.lower(),
            r_dummy_roster.stderr,
        )

        # Negative control: duplicated same-mode tamper reports (both python_optimized=True or both False) MUST be rejected!
        real_ctrls = [{"control": c, "kind": k, "status": "PASS"} for c, k in EXPECTED_CONTROLS]
        real_sha = hashlib.sha256(
            json.dumps(sorted(EXPECTED_CONTROLS), separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        real_opt_payload = {
            "python_optimized": True,
            "status": "PASS",
            "total_controls": total_exp,
            "expected_total_controls": total_exp,
            "positive_controls": pos_exp,
            "expected_positive_controls": pos_exp,
            "negative_controls": neg_exp,
            "expected_negative_controls": neg_exp,
            "roster_sha256": real_sha,
            "controls": real_ctrls,
        }
        real_std_payload = dict(real_opt_payload, python_optimized=False)
        dup_opt1 = tmp / "dup_opt1.json"
        dup_opt2 = tmp / "dup_opt2.json"
        dup_std1 = tmp / "dup_std1.json"
        dup_std2 = tmp / "dup_std2.json"
        dup_opt1.write_text(json.dumps(real_opt_payload), encoding="utf-8")
        dup_opt2.write_text(json.dumps(real_opt_payload), encoding="utf-8")
        dup_std1.write_text(json.dumps(real_std_payload), encoding="utf-8")
        dup_std2.write_text(json.dumps(real_std_payload), encoding="utf-8")
        r_dup_opt = run_cmd(["bash", str(v_all), "--check-tamper-roster-only", str(dup_opt1), str(dup_opt2)])
        r_dup_std = run_cmd(["bash", str(v_all), "--check-tamper-roster-only", str(dup_std1), str(dup_std2)])
        record(
            "verify_all_rejects_duplicated_same_mode_tamper_reports",
            "negative",
            r_dup_opt.returncode != 0 and "python_optimized" in r_dup_opt.stderr.lower()
            and r_dup_std.returncode != 0 and "python_optimized" in r_dup_std.stderr.lower(),
            f"opt_dup={r_dup_opt.stderr}, std_dup={r_dup_std.stderr}",
        )

        # =====================================================================
        # GROUP F: Deep Fail-Closed Text & Full PDF Hygiene Controls (26 controls)
        # ZERO SELF-EXEMPTION: every regular file in the bundle (including this script)
        # is scanned with the upgraded normalized scanner; __pycache__, *.pyc/*.pyo,
        # unrecognized extensions, and unsupported PDF /Filter encodings FAIL CLOSED!
        # =====================================================================
        self_path = pathlib.Path(__file__).resolve()
        all_hits, scan_info = scan_bundle_hygiene(root, self_path=self_path)
        record(
            "hygiene_all_files_fail_closed_zero_self_exemption",
            "positive",
            scan_info["self_scanned"]
            and scan_info["text_files_scanned"] >= 33
            and scan_info["pdf_files_scanned"] == 1
            and scan_info["unrecognized_files"] == 0
            and scan_info["bytecode_violations"] == 0
            and not all_hits,
            f"info={scan_info}, hits={all_hits[:5]}",
        )

        hyg_pyc = tmp / "hyg_pycache_bundle"
        (hyg_pyc / "audit" / "__pycache__").mkdir(parents=True)
        (hyg_pyc / "audit" / "__pycache__" / "notes.md").write_text(f"Leaked {synth_track}\n", encoding="utf-8")
        (hyg_pyc / "audit" / "__pycache__" / "foo.pyc").write_bytes(b"\x00\x01\x02\x03")
        pyc_hits, pyc_info = scan_bundle_hygiene(hyg_pyc)
        record(
            "hygiene_rejects_pycache_notes_and_pyc",
            "negative",
            pyc_info["bytecode_violations"] >= 2
            and any("__pycache__" in h for h in pyc_hits)
            and any("bytecode file" in h for h in pyc_hits)
            and any("internal_track_id" in h for h in pyc_hits),
            f"info={pyc_info}, hits={pyc_hits}",
        )

        hyg_yml = tmp / "hyg_yml_bundle"
        (hyg_yml / "audit").mkdir(parents=True)
        (hyg_yml / "audit" / "notes.yml").write_text(f"note: {synth_track}\n", encoding="utf-8")
        yml_hits, yml_info = scan_bundle_hygiene(hyg_yml)
        record(
            "hygiene_rejects_unrecognized_ext_yml",
            "negative",
            yml_info["unrecognized_files"] == 1
            and any("unrecognized file extension" in h for h in yml_hits)
            and any("internal_track_id" in h for h in yml_hits),
            f"info={yml_info}, hits={yml_hits}",
        )

        leak_hits = scan_text_hygiene(f"Sample leak with {synth_track} token", "synthetic")
        record("hygiene_rejects_synthetic_plaintext_leak", "negative", len(leak_hits) >= 1, "Failed to catch synthetic leak")

        rev_hits = scan_text_hygiene(f"Unresolved item {synth_review} in text", "synthetic_review")
        record("hygiene_rejects_synthetic_review_label", "negative", len(rev_hits) >= 1, "Failed to catch review label")

        ci_us_hits = scan_text_hygiene(f"track_{synth_track.lower()}_draft", "synthetic_ci_us")
        record(
            "hygiene_rejects_case_insensitive_underscore_token",
            "negative",
            any("internal_track_id" in h for h in ci_us_hits),
            f"Failed to catch case-insensitive underscore token: {ci_us_hits}",
        )

        despaced_src = " ".join(list(synth_track))
        desp_hits = scan_text_hygiene(f"Spaced source {despaced_src} marker", "synthetic_despaced_src")
        record(
            "hygiene_rejects_despaced_source_token",
            "negative",
            any("internal_track_id" in h for h in desp_hits),
            f"Failed to catch de-spaced source token: {desp_hits}",
        )

        # Negative control: clean file content inside leaked directory name and leaked file name
        hyg_path_b = tmp / "hyg_path_leak_bundle"
        (hyg_path_b / f"dir_{synth_track.lower()}").mkdir(parents=True)
        (hyg_path_b / f"dir_{synth_track.lower()}" / f"clean_{synth_rc.lower()}.md").write_text("Clean body only.\n", encoding="utf-8")
        path_hits, _ = scan_bundle_hygiene(hyg_path_b)
        record(
            "hygiene_rejects_leaked_filename_and_dirname",
            "negative",
            any("[dirname]" in h and "internal_track_id" in h for h in path_hits)
            and any("[filename]" in h and "internal_rc_id" in h for h in path_hits),
            f"Failed to catch leaked dirname/filename: hits={path_hits}",
        )

        # Negative control: NFKC fullwidth, zero-width char injection, and separator-split token
        fw_track = "".join(chr(ord(c) + 0xFEE0) for c in synth_track)
        zw_track = synth_track[0] + "\u200b" + synth_track[1] + "\u200d" + synth_track[2:]
        sep_track = synth_track[0] + "-" + synth_track[1] + "_" + synth_track[2:]
        hits_fw = scan_text_hygiene(f"Fullwidth {fw_track} marker", "synth_fw")
        hits_zw = scan_text_hygiene(f"ZeroWidth {zw_track} marker", "synth_zw")
        hits_sep = scan_text_hygiene(f"Separator {sep_track} marker", "synth_sep")
        record(
            "hygiene_rejects_nfkc_zerowidth_and_separator_split_token",
            "negative",
            any("internal_track_id" in h for h in hits_fw)
            and any("internal_track_id" in h for h in hits_zw)
            and any("internal_track_id" in h for h in hits_sep),
            f"fw={hits_fw}, zw={hits_zw}, sep={hits_sep}",
        )

        # Negative control: arbitrary Unicode Cf format chars (U+200E/U+2062), combining marks (U+0301/U+034F),
        # Cyrillic/Greek confusable homoglyphs (U+041A / U+039A), and multi-character separator runs
        cf_track = synth_track[0] + "\u200e" + synth_track[1] + "\u2062" + synth_track[2:]
        comb_track = synth_track[0] + "\u0301" + synth_track[1] + "\u034f" + synth_track[2:]
        cyr_track = synth_track[0] + "\u041a" + synth_track[2:]
        grk_track = synth_track[0] + "\u039a" + synth_track[2:]
        msep_track = synth_track[0] + "--.." + synth_track[1] + "__  " + synth_track[2:]
        hits_cf = scan_text_hygiene(f"Fmt {cf_track} marker", "synth_cf")
        hits_comb = scan_text_hygiene(f"Comb {comb_track} marker", "synth_comb")
        hits_cyr = scan_text_hygiene(f"Cyr {cyr_track} marker", "synth_cyr")
        hits_grk = scan_text_hygiene(f"Grk {grk_track} marker", "synth_grk")
        hits_msep = scan_text_hygiene(f"MultiSep {msep_track} marker", "synth_msep")
        record(
            "hygiene_rejects_unicode_cf_combining_confusable_and_multiseps",
            "negative",
            any("internal_track_id" in h for h in hits_cf)
            and any("internal_track_id" in h for h in hits_comb)
            and any("internal_track_id" in h for h in hits_cyr)
            and any("internal_track_id" in h for h in hits_grk)
            and any("internal_track_id" in h for h in hits_msep),
            f"cf={hits_cf}, comb={hits_comb}, cyr={hits_cyr}, grk={hits_grk}, msep={hits_msep}",
        )

        # Real ToUnicode CMap PDF prose extraction on shipped manuscript PDF
        pdf_path = root / "paper" / "kstrong_orientation_threshold_cert.pdf"
        require(pdf_path.is_file(), f"Missing release PDF for hygiene check: {pdf_path}")
        pdf_text, pdf_stats = extract_pdf_text_with_tounicode(pdf_path.read_bytes())

        prose_anchors = ("Houlberg", "digraph", "orientation", "Hakimi", "Lean")
        missing_anchors = [w for w in prose_anchors if w not in pdf_text]
        record(
            "hygiene_pdf_tounicode_prose_anchors",
            "positive",
            pdf_stats["cmap_count"] >= 1 and pdf_stats["page_count"] >= 1 and not missing_anchors,
            f"cmaps={pdf_stats['cmap_count']}, pages={pdf_stats['page_count']}, missing={missing_anchors}",
        )

        pdf_hits = scan_pdf_text_hygiene(pdf_text, "paper/kstrong_orientation_threshold_cert.pdf")
        record(
            "hygiene_pdf_tounicode_clean",
            "positive",
            pdf_stats["stream_count"] >= 1 and not pdf_hits,
            f"streams={pdf_stats['stream_count']}, hits={pdf_hits[:5]}",
        )

        # Real 2-byte CID ToUnicode glyph-ID negative control using an actual CMap from the shipped PDF
        chosen_cmap = None
        chosen_inv: dict[str, str] = {}
        for cm in pdf_stats["cmaps"]:
            inv: dict[str, str] = {}
            for (blen, code), ch in cm["map"].items():
                if blen == 2 and len(ch) == 1 and ch not in inv:
                    inv[ch] = f"{code:04X}"
            if all(ch in inv for ch in synth_track):
                chosen_cmap = cm
                chosen_inv = inv
                break
        require(chosen_cmap is not None, "Could not locate a 2-byte ToUnicode CMap covering negative-control glyphs in shipped PDF")
        cid_parts = [f"<{chosen_inv[ch]}>" for ch in synth_track]
        cid_stream = (
            f"BT /F1 11 Tf [{cid_parts[0]} -20 {cid_parts[1]} -15 {cid_parts[2]} {cid_parts[3]}] TJ ET"
        ).encode("ascii")
        require(synth_track.encode("ascii") not in cid_stream, "CID test stream unexpectedly contained plaintext")
        cid_cmap_comp = zlib.compress(chosen_cmap["raw"])
        cid_cont_comp = zlib.compress(cid_stream)
        synth_cid_pdf = (
            b"%PDF-1.5\n"
            b"1 0 obj << /Type /Page /Resources << /Font << /F1 2 0 R >> >> /Contents 4 0 R >> endobj\n"
            b"2 0 obj << /Type /Font /Subtype /Type0 /ToUnicode 3 0 R >> endobj\n"
            b"3 0 obj << /Filter /FlateDecode /Length " + str(len(cid_cmap_comp)).encode("ascii") + b" >>\nstream\n"
            + cid_cmap_comp + b"\nendstream\nendobj\n"
            b"4 0 obj << /Filter /FlateDecode /Length " + str(len(cid_cont_comp)).encode("ascii") + b" >>\nstream\n"
            + cid_cont_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        cid_text, cid_stats = extract_pdf_text_with_tounicode(synth_cid_pdf)
        cid_hits = scan_text_hygiene(cid_text, "synthetic_cid_tounicode.pdf")
        record(
            "hygiene_pdf_rejects_cid_tounicode_forbidden_token",
            "negative",
            cid_stats["cmap_count"] == 1 and len(cid_hits) >= 1,
            f"Failed to catch 2-byte CID ToUnicode token: text={cid_text!r}",
        )

        # Synthetic PDF Flate + kerned TJ negative control
        kerned_payload = f"BT /F1 12 Tf [({synth_track[0]}) -20 ({synth_track[1]}) -15 ({synth_track[2:]})] TJ ET".encode("ascii")
        kerned_comp = zlib.compress(kerned_payload)
        synth_pdf = (
            b"%PDF-1.4\n1 0 obj\n<< /Filter /FlateDecode /Length "
            + str(len(kerned_comp)).encode("ascii")
            + b" >>\nstream\n" + kerned_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        synth_text, synth_stats = extract_pdf_text_with_tounicode(synth_pdf)
        synth_hits = scan_pdf_text_hygiene(synth_text, "synthetic_kerned.pdf")
        record(
            "hygiene_pdf_rejects_kerned_tj_forbidden_token",
            "negative",
            synth_stats["stream_count"] == 1 and len(synth_hits) >= 1,
            f"Failed to catch kerned TJ token: text={synth_text!r}",
        )

        # Synthetic PDF UTF-16BE <feff...> /Title negative control
        u16_title = f"Study {synth_track}".encode("utf-16-be")
        u16_hex = ("feff" + u16_title.hex()).encode("ascii")
        synth_u16_pdf = (
            b"%PDF-1.5\n"
            b"1 0 obj << /Title <" + u16_hex + b"> /Author (Clean Author) >> endobj\n%%EOF\n"
        )
        u16_text, u16_stats = extract_pdf_text_with_tounicode(synth_u16_pdf)
        u16_hits = scan_pdf_text_hygiene(u16_text, "synthetic_utf16be_title.pdf")
        record(
            "hygiene_pdf_rejects_utf16be_title_token",
            "negative",
            u16_stats["metadata_string_count"] >= 1 and len(u16_hits) >= 1,
            f"Failed to catch UTF-16BE /Title token: text={u16_text!r}",
        )

        # Synthetic PDF /Keywords (hex) + /URI link annotation negative control
        kw_hex = f"KW-{synth_rc}".encode("ascii").hex().encode("ascii")
        uri_str = f"https://example.org/{synth_track}".encode("ascii")
        synth_uri_pdf = (
            b"%PDF-1.5\n"
            b"1 0 obj << /Keywords <" + kw_hex + b"> >> endobj\n"
            b"2 0 obj << /Type /Annot /Subtype /Link /A << /S /URI /URI (" + uri_str + b") >> >> endobj\n%%EOF\n"
        )
        uri_text, _ = extract_pdf_text_with_tounicode(synth_uri_pdf)
        uri_hits = scan_pdf_text_hygiene(uri_text, "synthetic_uri_kw.pdf")
        record(
            "hygiene_pdf_rejects_uri_and_keywords_token",
            "negative",
            any("internal_track_id" in h for h in uri_hits) and any("internal_rc_id" in h for h in uri_hits),
            f"Failed to catch /URI and /Keywords tokens: text={uri_text!r}, hits={uri_hits}",
        )

        # Synthetic PDF percent-encoded /URI negative control
        pct_uri = f"https://example.org/%{ord(synth_track[0]):02X}%{ord(synth_track[1]):02X}{synth_track[2:]}".encode("ascii")
        synth_pct_pdf = (
            b"%PDF-1.5\n"
            b"1 0 obj << /Type /Annot /Subtype /Link /A << /S /URI /URI (" + pct_uri + b") >> >> endobj\n%%EOF\n"
        )
        pct_text, _ = extract_pdf_text_with_tounicode(synth_pct_pdf)
        pct_hits = scan_pdf_text_hygiene(pct_text, "synthetic_pct_uri.pdf")
        record(
            "hygiene_pdf_rejects_percent_encoded_uri_token",
            "negative",
            any("internal_track_id" in h for h in pct_hits),
            f"Failed to catch percent-encoded /URI token: text={pct_text!r}, hits={pct_hits}",
        )

        # Synthetic PDF /Outlines bookmark UTF-16BE /Title negative control
        bm_hex = ("feff" + f"Section {synth_wave}".encode("utf-16-be").hex()).encode("ascii")
        synth_bm_pdf = (
            b"%PDF-1.5\n"
            b"1 0 obj << /Type /Outlines /First 2 0 R /Last 2 0 R >> endobj\n"
            b"2 0 obj << /Title <" + bm_hex + b"> /Parent 1 0 R >> endobj\n%%EOF\n"
        )
        bm_text, _ = extract_pdf_text_with_tounicode(synth_bm_pdf)
        bm_hits = scan_pdf_text_hygiene(bm_text, "synthetic_outline.pdf")
        record(
            "hygiene_pdf_rejects_outline_bookmark_token",
            "negative",
            any("internal_wave_id" in h for h in bm_hits),
            f"Failed to catch /Outlines bookmark token: text={bm_text!r}, hits={bm_hits}",
        )

        # Synthetic PDF hyphenated line-break negative control
        hyph_payload = f"BT /F1 12 Tf ({synth_track[:2]}-) Tj 0 -14 Td ({synth_track[2:]}) Tj ET".encode("ascii")
        hyph_comp = zlib.compress(hyph_payload)
        synth_hyph_pdf = (
            b"%PDF-1.4\n1 0 obj\n<< /Filter /FlateDecode /Length "
            + str(len(hyph_comp)).encode("ascii")
            + b" >>\nstream\n" + hyph_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        hyph_text, _ = extract_pdf_text_with_tounicode(synth_hyph_pdf)
        hyph_hits = scan_pdf_text_hygiene(hyph_text, "synthetic_hyphenated.pdf")
        record(
            "hygiene_pdf_rejects_hyphenated_linebreak_token",
            "negative",
            any("internal_track_id" in h for h in hyph_hits),
            f"Failed to catch hyphenated line-break token: text={hyph_text!r}, hits={hyph_hits}",
        )

        # Synthetic PDF /ActualText inline marked-content dictionary negative control
        act_payload = f"BT /Span << /ActualText ({synth_track}) >> BDC /F1 12 Tf (Clean) Tj EMC ET".encode("ascii")
        act_comp = zlib.compress(act_payload)
        synth_act_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Filter /FlateDecode /Length "
            + str(len(act_comp)).encode("ascii")
            + b" >>\nstream\n" + act_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        act_text, _ = extract_pdf_text_with_tounicode(synth_act_pdf)
        act_hits = scan_pdf_text_hygiene(act_text, "synthetic_actualtext.pdf")
        record(
            "hygiene_pdf_rejects_actualtext_token",
            "negative",
            any("internal_track_id" in h for h in act_hits),
            f"Failed to catch /ActualText token: text={act_text!r}, hits={act_hits}",
        )

        # Synthetic PDF comment negative control
        synth_comm_pdf = f"%PDF-1.5\n% hidden {synth_track} note\n1 0 obj << /Author (Clean) >> endobj\n%%EOF\n".encode("ascii")
        comm_text, _ = extract_pdf_text_with_tounicode(synth_comm_pdf)
        comm_hits = scan_pdf_text_hygiene(comm_text, "synthetic_comment.pdf")
        record(
            "hygiene_pdf_rejects_comment_token",
            "negative",
            any("internal_track_id" in h for h in comm_hits),
            f"Failed to catch PDF comment token: text={comm_text!r}, hits={comm_hits}",
        )

        # Synthetic PDF /ASCIIHexDecode stream negative control
        ahx_raw = f"BT /F1 12 Tf ({synth_track}) Tj ET".encode("ascii")
        ahx_encoded = (ahx_raw.hex() + ">").encode("ascii")
        synth_ahx_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Filter /ASCIIHexDecode /Length "
            + str(len(ahx_encoded)).encode("ascii")
            + b" >>\nstream\n" + ahx_encoded + b"\nendstream\nendobj\n%%EOF\n"
        )
        ahx_text, _ = extract_pdf_text_with_tounicode(synth_ahx_pdf)
        ahx_hits = scan_pdf_text_hygiene(ahx_text, "synthetic_asciihex.pdf")
        record(
            "hygiene_pdf_rejects_asciihex_stream_token",
            "negative",
            any("internal_track_id" in h for h in ahx_hits),
            f"Failed to catch ASCIIHexDecode stream token: text={ahx_text!r}, hits={ahx_hits}",
        )

        # Synthetic PDF unsupported /Filter negative control (must fail closed!)
        synth_lzw_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Filter /LZWDecode /Length 4 >>\nstream\n\x80\x01\x02\x03\nendstream\nendobj\n%%EOF\n"
        )
        lzw_err = ""
        lzw_rejected = False
        try:
            extract_pdf_text_with_tounicode(synth_lzw_pdf)
        except RuntimeError as exc:
            lzw_rejected = True
            lzw_err = str(exc)
        record(
            "hygiene_pdf_rejects_unsupported_filter",
            "negative",
            lzw_rejected and "unsupported pdf stream /filter" in lzw_err.lower(),
            f"Unsupported /Filter was not rejected fail-closed: err={lzw_err!r}",
        )

        # Synthetic PDF /Encrypt fail-closed negative control
        synth_enc_pdf = (
            b"%PDF-1.5\n1 0 obj << /Type /Catalog >> endobj\n"
            b"trailer << /Root 1 0 R /Encrypt 2 0 R >>\n%%EOF\n"
        )
        enc_err = ""
        enc_rejected = False
        try:
            extract_pdf_text_with_tounicode(synth_enc_pdf)
        except RuntimeError as exc:
            enc_rejected = True
            enc_err = str(exc)
        record(
            "hygiene_pdf_rejects_encrypt",
            "negative",
            enc_rejected and "/encrypt" in enc_err.lower(),
            f"Encrypted PDF was not rejected fail-closed: err={enc_err!r}",
        )

        # Synthetic PDF external stream reference (/F) fail-closed negative control
        synth_extf_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /F (external_secret.dat) /Length 0 >>\nstream\n\nendstream\nendobj\n%%EOF\n"
        )
        extf_err = ""
        extf_rejected = False
        try:
            extract_pdf_text_with_tounicode(synth_extf_pdf)
        except RuntimeError as exc:
            extf_rejected = True
            extf_err = str(exc)
        record(
            "hygiene_pdf_rejects_external_stream_f",
            "negative",
            extf_rejected and "external pdf stream reference" in extf_err.lower(),
            f"External /F stream reference was not rejected fail-closed: err={extf_err!r}",
        )

        # Synthetic PDF /DecodeParms /Predictor > 1 fail-closed negative control
        pred_comp = zlib.compress(b"\x02\x00\x01\x02\x03")
        synth_pred_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Filter /FlateDecode /DecodeParms << /Predictor 12 /Columns 4 >> /Length "
            + str(len(pred_comp)).encode("ascii")
            + b" >>\nstream\n" + pred_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        pred_err = ""
        pred_rejected = False
        try:
            extract_pdf_text_with_tounicode(synth_pred_pdf)
        except RuntimeError as exc:
            pred_rejected = True
            pred_err = str(exc)
        record(
            "hygiene_pdf_rejects_predictor_gt_1",
            "negative",
            pred_rejected and "/predictor 12" in pred_err.lower(),
            f"/Predictor > 1 was not rejected fail-closed: err={pred_err!r}",
        )

        # Synthetic malformed /ObjStm fail-closed negative control (must NOT be silently skipped!)
        bad_objstm_comp = zlib.compress(b"10 0 ")
        synth_objstm_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Type /ObjStm /N 2 /First 5 /Filter /FlateDecode /Length "
            + str(len(bad_objstm_comp)).encode("ascii")
            + b" >>\nstream\n" + bad_objstm_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        objstm_err = ""
        objstm_rejected = False
        try:
            extract_pdf_text_with_tounicode(synth_objstm_pdf)
        except RuntimeError as exc:
            objstm_rejected = True
            objstm_err = str(exc)
        record(
            "hygiene_pdf_rejects_malformed_objstm",
            "negative",
            objstm_rejected and "malformed pdf /objstm" in objstm_err.lower(),
            f"Malformed /ObjStm was not rejected fail-closed: err={objstm_err!r}",
        )

        # Synthetic PDF indirect /Length reference stream with synthetic forbidden token
        indlen_payload = f"BT /F1 12 Tf ({synth_track}) Tj ET".encode("ascii")
        indlen_comp = zlib.compress(indlen_payload)
        synth_indlen_pdf = (
            b"%PDF-1.5\n"
            b"1 0 obj\n<< /Filter /FlateDecode /Length 2 0 R >>\nstream\n"
            + indlen_comp + b"\nendstream\nendobj\n"
            b"2 0 obj\n" + str(len(indlen_comp)).encode("ascii") + b"\nendobj\n%%EOF\n"
        )
        indlen_text, indlen_stats = extract_pdf_text_with_tounicode(synth_indlen_pdf)
        indlen_hits = scan_pdf_text_hygiene(indlen_text, "synthetic_indirect_length.pdf")
        record(
            "hygiene_pdf_rejects_indirect_length_stream_token",
            "negative",
            indlen_stats["stream_count"] == 1 and any("internal_track_id" in h for h in indlen_hits),
            f"Failed to catch indirect-/Length stream token: text={indlen_text!r}, hits={indlen_hits}",
        )

        # Synthetic PDF #XX hex-escaped dictionary keys: /#46ilter, /#45ncrypt (after trailer comment), /#46
        hex_filt_pdf = b"%PDF-1.5\n1 0 obj\n<< /#46ilter /LZWDecode /Length 4 >>\nstream\n\x80\x01\x02\x03\nendstream\nendobj\n%%EOF\n"
        hex_enc_pdf = b"%PDF-1.5\n1 0 obj << /Type /Catalog >> endobj\ntrailer % comment\n<< /Root 1 0 R /#45ncrypt 2 0 R >>\n%%EOF\n"
        hex_extf_pdf = b"%PDF-1.5\n1 0 obj\n<< /#46 (secret.dat) /Length 0 >>\nstream\n\nendstream\nendobj\n%%EOF\n"
        hex_checks_ok = True
        hex_diags = []
        for h_label, h_pdf, h_kw in (
            ("hex_filter", hex_filt_pdf, "unsupported pdf stream /filter"),
            ("hex_encrypt", hex_enc_pdf, "/encrypt"),
            ("hex_extf", hex_extf_pdf, "external pdf stream reference"),
        ):
            try:
                extract_pdf_text_with_tounicode(h_pdf)
                hex_checks_ok = False
                hex_diags.append(f"{h_label}: unexpectedly accepted")
            except RuntimeError as exc:
                if h_kw not in str(exc).lower():
                    hex_checks_ok = False
                    hex_diags.append(f"{h_label}: wrong err={exc!r}")
        record("hygiene_pdf_rejects_hex_escaped_keys", "negative", hex_checks_ok, "; ".join(hex_diags))

        # Synthetic PDF unresolved entry inside /Filter array
        ufilt_comp = zlib.compress(b"BT (Clean) Tj ET")
        synth_ufilt_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Filter [/FlateDecode 99 0 R] /Length "
            + str(len(ufilt_comp)).encode("ascii")
            + b" >>\nstream\n" + ufilt_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        ufilt_err = ""
        ufilt_rej = False
        try:
            extract_pdf_text_with_tounicode(synth_ufilt_pdf)
        except RuntimeError as exc:
            ufilt_rej = True
            ufilt_err = str(exc)
        record(
            "hygiene_pdf_rejects_unresolved_filter_array_entry",
            "negative",
            ufilt_rej and "unresolved indirect entry" in ufilt_err.lower(),
            f"Unresolved /Filter array entry not rejected: err={ufilt_err!r}",
        )

        # Synthetic PDF empty /ObjStm body fail-closed negative control
        empty_objstm_comp = zlib.compress(b"")
        synth_empty_objstm = (
            b"%PDF-1.5\n1 0 obj\n<< /Type /ObjStm /N 0 /First 0 /Filter /FlateDecode /Length "
            + str(len(empty_objstm_comp)).encode("ascii")
            + b" >>\nstream\n" + empty_objstm_comp + b"\nendstream\nendobj\n%%EOF\n"
        )
        eobj_err = ""
        eobj_rej = False
        try:
            extract_pdf_text_with_tounicode(synth_empty_objstm)
        except RuntimeError as exc:
            eobj_rej = True
            eobj_err = str(exc)
        record(
            "hygiene_pdf_rejects_empty_objstm",
            "negative",
            eobj_rej and "empty" in eobj_err.lower(),
            f"Empty /ObjStm was not rejected: err={eobj_err!r}",
        )

        # Synthetic PDF trailing payload after %%EOF, duplicate object number, and leftover Flate bytes
        trail_pdf = b"%PDF-1.5\n1 0 obj << /Author (Clean) >> endobj\n%%EOF\nTRAILING_JUNK\n"
        dup_pdf = b"%PDF-1.5\n1 0 obj << /Author (A) >> endobj\n1 0 obj << /Author (B) >> endobj\n%%EOF\n"
        leftover_flate = zlib.compress(b"BT (Clean) Tj ET") + b"EXTRA_UNCONSUMED"
        leftover_pdf = (
            b"%PDF-1.5\n1 0 obj\n<< /Filter /FlateDecode /Length "
            + str(len(leftover_flate)).encode("ascii")
            + b" >>\nstream\n" + leftover_flate + b"\nendstream\nendobj\n%%EOF\n"
        )
        struct_ok = True
        struct_diags = []
        for s_lbl, s_pdf, s_kw in (
            ("trailing_eof", trail_pdf, "trailing payload"),
            ("dup_obj", dup_pdf, "duplicate pdf object number"),
            ("leftover_flate", leftover_pdf, "unconsumed trailing compressed data"),
        ):
            try:
                extract_pdf_text_with_tounicode(s_pdf)
                struct_ok = False
                struct_diags.append(f"{s_lbl}: unexpectedly accepted")
            except RuntimeError as exc:
                if s_kw not in str(exc).lower():
                    struct_ok = False
                    struct_diags.append(f"{s_lbl}: wrong err={exc!r}")
        record(
            "hygiene_pdf_rejects_trailing_eof_dup_obj_and_leftover_flate",
            "negative",
            struct_ok,
            "; ".join(struct_diags),
        )

    # Assert exact roster set equality, uniqueness, and exact totals before emitting PASS
    actual_roster = [(x["control"], x["kind"]) for x in results]
    require(len(actual_roster) == len(set(c for c, _ in actual_roster)), "Duplicate executed control detected")
    expected_set = set(EXPECTED_CONTROLS)
    actual_set = set(actual_roster)
    require(
        actual_set == expected_set,
        f"Control roster mismatch! missing={sorted(expected_set - actual_set)}, extra={sorted(actual_set - expected_set)}",
    )
    exp_pos = sum(1 for _, k in EXPECTED_CONTROLS if k == "positive")
    exp_neg = sum(1 for _, k in EXPECTED_CONTROLS if k == "negative")
    pos_count = sum(1 for x in results if x["kind"] == "positive")
    neg_count = sum(1 for x in results if x["kind"] == "negative")
    require(len(results) == len(EXPECTED_CONTROLS) == 140, f"Unexpected total controls: {len(results)}")
    require(pos_count == exp_pos == 15, f"Unexpected positive controls: {pos_count}")
    require(neg_count == exp_neg == 125, f"Unexpected negative controls: {neg_count}")
    roster_canon = json.dumps(sorted(EXPECTED_CONTROLS), separators=(",", ":")).encode("utf-8")
    roster_sha256 = hashlib.sha256(roster_canon).hexdigest()

    summary = {
        "suite": "adversarial_tamper_and_hygiene",
        "python_optimized": not __debug__,
        "total_controls": len(results),
        "positive_controls": pos_count,
        "negative_controls": neg_count,
        "expected_total_controls": len(EXPECTED_CONTROLS),
        "expected_positive_controls": exp_pos,
        "expected_negative_controls": exp_neg,
        "roster_sha256": roster_sha256,
        "zero_self_exemption": True,
        "pdf_tounicode_cmap_decoded": True,
        "pdf_tj_kerning_joined": True,
        "pdf_metadata_uri_outlines_decoded": True,
        "pdf_dehyphenation_checked": True,
        "pdf_fail_closed_filters": True,
        "fail_closed_file_hygiene": True,
        "statement_fidelity_tested": True,
        "status": "PASS",
        "controls": results,
    }
    if args.out_json:
        out_p = pathlib.Path(args.out_json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"TAMPER_SUITE_OK: {len(results)}/{len(EXPECTED_CONTROLS)} controls passed "
        f"(positive={pos_count}/{exp_pos}, negative={neg_count}/{exp_neg}, opt={not __debug__}, "
        f"zero_self_exemption=true, pdf_tounicode_cmap=true, pdf_fail_closed_filters=true, statement_fidelity=true)"
    )


if __name__ == "__main__":
    main()

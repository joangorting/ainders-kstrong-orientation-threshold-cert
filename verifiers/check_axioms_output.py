#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Strict #print axioms parser: enforces exact 45-declaration root coverage (44 theorems +
frozenEdgeSign), no duplicates, explicit final LF termination, strict rejection of all ASCII
control characters (0x00..0x09, 0x0B..0x1F, 0x7F) and non-ASCII whitespace/separators BEFORE
stripping, strictly ASCII space/LF whitespace only, no empty comma-separated axiom entries,
and no axioms outside the standard allowlist {propext, Classical.choice, Quot.sound}."""
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_DECLARATIONS = [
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


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_axioms_bytes(raw_bytes: bytes) -> int:
    require(len(raw_bytes) > 0, "Empty #print axioms output")
    require(raw_bytes.endswith(b"\n"), "Missing final LF newline in #print axioms output")
    for idx, b in enumerate(raw_bytes):
        if b == 0x0A:
            continue
        require(
            0x20 <= b <= 0x7E or b >= 0x80,
            f"Forbidden ASCII control character 0x{b:02x} at byte offset {idx} in #print axioms output",
        )
    text = raw_bytes.decode("utf-8")
    for idx, ch in enumerate(text):
        if ch in (" ", "\n"):
            continue
        code = ord(ch)
        require(
            not ch.isspace() and not (0x7F <= code <= 0x9F),
            f"Forbidden whitespace or control character U+{code:04X} ({ch!r}) at index {idx} in #print axioms output",
        )

    lines = text[:-1].split("\n")
    require(len(lines) > 0, "Empty #print axioms output")

    pat_deps = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]$")
    pat_none = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms$")

    seen = {}
    for lineno, ln in enumerate(lines, 1):
        require(ln != "", f"Blank line forbidden in #print axioms output at line {lineno}")
        require(ln == ln.strip(" "), f"Leading or trailing space forbidden at line {lineno}: {ln!r}")
        m1 = pat_deps.match(ln)
        m2 = pat_none.match(ln)
        require(m1 is not None or m2 is not None, f"Unrecognized #print axioms line {lineno}: {ln!r}")
        if m1 is not None:
            decl = m1.group(1)
            raw_ax = m1.group(2)
            require(raw_ax.strip(" ") != "", f"Empty axiom brackets in 'depends on axioms' line for {decl}")
            parts = raw_ax.split(",")
            axioms = []
            for part in parts:
                tok = part.strip(" ")
                require(tok != "", f"Empty comma-separated axiom entry for {decl}: {raw_ax!r}")
                axioms.append(tok)
            require(len(axioms) == len(set(axioms)), f"Duplicate axioms in line for {decl}: {axioms}")
            bad = sorted(set(axioms) - ALLOWED_AXIOMS)
            require(not bad, f"Unpermitted axioms for {decl}: {bad}")
            require(decl not in seen, f"Duplicate declaration entry: {decl}")
            seen[decl] = set(axioms)
        else:
            decl = m2.group(1)
            require(decl not in seen, f"Duplicate declaration entry: {decl}")
            seen[decl] = set()

    expected_set = set(EXPECTED_DECLARATIONS)
    missing = sorted(expected_set - set(seen.keys()))
    extra = sorted(set(seen.keys()) - expected_set)
    require(not missing, f"Missing expected declarations in #print axioms output: {missing}")
    require(not extra, f"Unexpected extra declarations in #print axioms output: {extra}")
    return len(seen)


def main() -> None:
    if len(sys.argv) != 2:
        raise RuntimeError("Usage: check_axioms_output.py <axioms_stdout_file>")
    with open(sys.argv[1], "rb") as f:
        raw = f.read()
    count = check_axioms_bytes(raw)
    print(
        f"AXIOM_AUDIT_OK: {count}/{len(EXPECTED_DECLARATIONS)} exported root declarations verified, "
        f"no axioms outside standard allowlist {sorted(ALLOWED_AXIOMS)}"
    )


if __name__ == "__main__":
    main()

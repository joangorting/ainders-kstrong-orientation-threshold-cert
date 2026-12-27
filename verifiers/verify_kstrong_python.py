#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Independent zero-float Python stdlib computational verifier for KStrongThresholdCert.

Computes independent exact arbitrary-precision Python `int` cross-checks of concrete
numerical inequalities, finite tables, and finite-order benchmarks supporting the
machine-checked Lean 4.36.0 proof (the universal theorems themselves are proved in Lean):
  1. Lean-evaluated constant synchronization against PrintConstants.lean output
     (required in certification mode; explicit `--self-test` tags output `mode=self_test`).
  2. Exact integer verification of 19 concrete inequalities (base ratios, reservoir
     conversion 32*7^8 <= 11*8^8 with exact margin 75,744, all 7 Lean poly_n_lt_two_pow_div
     calls at n0 = 10^9, Event H overhead, universal_block_mgf, and signed single-coordinate
     MGF tables for both 4/4 and 2/3/3 distributions across both sign choices).
  3. Exhaustive check of Fin 8 x Fin 8 pairwise disagreement weights (<= 110) and
     64 pool-size triples covering all 8 three-cluster parity patterns (chooseCrossSigns).
  4. Finite-order sharpness checks for 42 pairs (k in {1..6}, n in [k+1, 3k]), including
     exhaustive orientation checks on 8 parameter pairs at 4 vertex orders (n = 2, 3, 4, 5).
  5. Constructive Hakimi orientation algorithm checks on 5 finite benchmark graphs.
  6. Exact k-strong connectivity checks (all C(n, k-1) separator deletions via BFS)
     for 8 concrete wall digraphs at n = 3k + 1 (k in {1, 2, 3, 4}).
"""

import argparse
import hashlib
import itertools
import json
import os


EXPECTED_CONSTANTS = {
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


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def is_ascii_decimal_digits(s: str) -> bool:
    return len(s) > 0 and s.isascii() and all("0" <= ch <= "9" for ch in s)


def trim_ascii_space_tab_bytes(raw: bytes) -> bytes:
    return raw.strip(b" \t")


def parse_constants_bytes(data: bytes) -> dict:
    for b in data:
        require(b < 0x80, f"Non-ASCII byte 0x{b:02x} in constants file (non-integer/invalid ASCII)")
        require(
            b in (0x09, 0x0A, 0x0D) or (0x20 <= b <= 0x7E),
            f"Forbidden ASCII control byte 0x{b:02x} in constants file",
        )
    out = {}
    for raw_line in data.split(b"\n"):
        if raw_line.endswith(b"\r"):
            raw_line = raw_line[:-1]
        require(b"\r" not in raw_line, "Stray carriage return in constants file")
        line_b = trim_ascii_space_tab_bytes(raw_line)
        if not line_b:
            continue
        line = line_b.decode("ascii")
        require("=" in line, f"Malformed constant export line: {line!r}")
        k_b, v_b = line_b.split(b"=", 1)
        k = trim_ascii_space_tab_bytes(k_b).decode("ascii")
        v = trim_ascii_space_tab_bytes(v_b).decode("ascii")
        require(len(k) > 0 and len(v) > 0, f"Empty key or value in line: {line!r}")
        require(k not in out, f"Duplicate constant key: {k!r}")
        require(is_ascii_decimal_digits(v), f"Non-integer constant value for {k!r}: {v!r}")
        out[k] = int(v)
    return out


def verify_constants(constants_path: str | None, self_test: bool) -> dict:
    if self_test:
        require(constants_path is None, "--self-test cannot be combined with --constants")
        return dict(EXPECTED_CONSTANTS)
    require(
        constants_path is not None and len(constants_path.strip(" \t")) > 0,
        "--constants <path> is required in certification mode (use --self-test for offline mode)",
    )
    with open(constants_path, "rb") as f:
        parsed = parse_constants_bytes(f.read())
    require(
        set(parsed.keys()) == set(EXPECTED_CONSTANTS.keys()),
        f"Constant key mismatch: got {sorted(parsed.keys())}, expected {sorted(EXPECTED_CONSTANTS.keys())}",
    )
    for k, exp in EXPECTED_CONSTANTS.items():
        require(parsed[k] == exp, f"Constant {k} mismatch: Lean={parsed[k]}, expected={exp}")
    # Structural parameter consistency
    require(parsed["R_reg1"] == (parsed["C_reg1"] - 1) + 8 * parsed["Lambda_reg1"], "R_reg1 formula mismatch")
    require(parsed["R_reg2"] == (parsed["C_reg2"] - 1) + 8 * parsed["Lambda_reg2"], "R_reg2 formula mismatch")
    require(3 * (parsed["C_reg2"] - 2) < parsed["T_disagree"], "Small-side disagreement gap violated")
    return parsed


def verify_exact_inequalities(consts: dict) -> dict:
    n0 = consts["n0_threshold"]
    K = consts["K_part"]
    C1, L1, R1 = consts["C_reg1"], consts["Lambda_reg1"], consts["R_reg1"]
    C2, L2, R2 = consts["C_reg2"], consts["Lambda_reg2"], consts["R_reg2"]
    T_dis = consts["T_disagree"]

    checks = []

    # 1. Exact base ratio inequalities
    ratios = [
        ("step_16_11", 2 * (11 ** 2) <= 16 ** 2),
        ("step_8_5", 2 * (5 ** 2) <= 8 ** 2),
        ("step_64_55", 2 * (55 ** 5) <= 64 ** 5),
        ("step_343_250", 2 * (250 ** 3) <= 343 ** 3),
        ("step_4096_1875", 2 * 1875 <= 4096),
        ("pow_101_120_ge", 343 * (100 ** 120) <= 125 * (101 ** 120)),
        ("small_hakimi_divisor", 1668 * 2500 <= 3 * 1_400_000),
        ("small_hakimi_B834", 25 * 100 <= 834 * 3),
        (
            "reservoir_conversion_32_7_8",
            32 * (7 ** 8) <= 11 * (8 ** 8) and (11 * (8 ** 8) - 32 * (7 ** 8) == 75_744),
        ),
    ]
    for name, ok in ratios:
        require(ok, f"Base ratio inequality failed: {name}")
        checks.append(name)

    # 2. Exact poly_n_lt_two_pow_div checks at n0 = 10^9
    def check_poly_div(name: str, c: int, B: int, D: int, aB: int, ac: int, aq: int) -> None:
        Q0 = n0 // c
        require(Q0 >= 1, f"{name}: Q0 < 1")
        require(2 * D <= Q0, f"{name}: 2*D > Q0")
        require(B < (1 << aB), f"{name}: B >= 2^aB")
        require(2 * c < (1 << ac), f"{name}: 2*c >= 2^ac")
        require(Q0 < (1 << aq), f"{name}: Q0 >= 2^aq")
        require(aB + (ac + aq) * D <= Q0, f"{name}: exponent bound failed ({aB + (ac + aq) * D} > {Q0})")
        # Direct exact comparison at n0 (using bit_length to avoid allocating 2^10^8)
        lhs = B * (n0 ** D)
        require(lhs.bit_length() <= Q0, f"{name}: direct bit_length check failed at n0")
        checks.append(name)

    check_poly_div("reg1_vertex_tail", 125_000, 8, 1, 4, 19, 13)
    reg1_low_exp = 2 + C1 + 2 * R1
    check_poly_div("reg1_low_cuts", 100_000, 1 << reg1_low_exp, 2 * R1 + 2, reg1_low_exp + 1, 18, 14)
    require(n0 // 100_000 <= n0 // 3, "reg1_low_cuts divisor monotonicity failed")
    check_poly_div("reg2_hakimi_small", 1_400_000, 120, 8, 7, 22, 10)
    check_poly_div("reg2_hakimi_large", 3, 120, 6, 7, 3, 29)
    check_poly_div("reg2_mid_cuts", 1, 8, 6, 4, 2, 30)
    check_poly_div("reg2_low_cuts", 7, 1, 8 + 2 * R2, 1, 4, 28)
    require(3 + 2 * R2 + (n0 // 7) <= n0 // 6, "reg2_low_cuts exponent margin failed")
    check_poly_div("reg2_pair_disagree", 21, 1, 8, 1, 6, 26)
    require(3 + T_dis + (n0 // 21) <= n0 // 20, "reg2_pair_disagree exponent margin failed")

    # 3. Event H overhead bound: (2*K*n0 + 1)^3 <= n0^6
    require((2 * K * n0 + 1) ** 3 <= n0 ** 6, "Event H overhead (2Kn+1)^3 <= n^6 failed")
    checks.append("event_H_overhead_n6")

    # 4. Exact universal_block_mgf check for B in {1..60, 250, 834}
    block_grid = list(range(1, 61)) + [250, 834]
    for M in block_grid:
        P = M + 1
        Q = M
        lhs = ((P * P + Q * Q) ** M) * Q * (2 * M + 1)
        rhs = ((2 * P * Q) ** M) * P * (2 * M)
        require(lhs <= rhs, f"universal_block_mgf failed at M={M}")
    checks.append("universal_block_mgf_grid")

    # 5. Exact signed single-coordinate MGF bound sum_{x in Fin 8} w(sign(x)) <= 4*(P^2 + Q^2)
    #    (equivalently E[(P/Q)^xi] <= (P^2 + Q^2)/(2PQ)) for both 4/4 and 2/3/3 distributions
    #    under both +xi and -xi sign choices across all 62 block sizes.
    for B in block_grid:
        P = B + 1
        Q = B
        rhs_coord = 4 * (P * P + Q * Q)
        for dist_kind in ("uniform_4_4", "reg2_2_3_3"):
            for flip in (1, -1):
                total = 0
                for x in range(8):
                    if dist_kind == "uniform_4_4":
                        s = 1 if x < 4 else -1
                    else:
                        s = 0 if x < 2 else (1 if x < 5 else -1)
                    s *= flip
                    if s == 1:
                        total += P * P
                    elif s == 0:
                        total += P * Q
                    else:
                        total += Q * Q
                require(
                    total <= rhs_coord,
                    f"signed_single_coord_mgf_table failed at B={B}, dist={dist_kind}, flip={flip}",
                )
    checks.append("signed_single_coord_mgf_table")

    return {"checks_passed": len(checks), "check_names": checks}


def verify_fin8_and_parity_tables() -> dict:
    # 1. Exhaustive Fin 8 x Fin 8 pairwise disagreement weight table (16 configs)
    max_weight = 0
    for b1 in (False, True):
        for c1 in (False, True):
            for b2 in (False, True):
                for c2 in (False, True):
                    total = 0
                    for x in range(8):
                        s1 = (1 if x < 4 else -1) if c1 else (1 if 2 <= x < 5 else (-1 if x >= 5 else 0))
                        if not b1:
                            s1 = -s1
                        for y in range(8):
                            s2 = (1 if y < 4 else -1) if c2 else (1 if 2 <= y < 5 else (-1 if y >= 5 else 0))
                            if not b2:
                                s2 = -s2
                            disagree = (s1 == 1 and s2 == -1) or (s1 == -1 and s2 == 1)
                            total += 1 if disagree else 2
                    require(total <= 110, f"Pair disagreement weight {total} > 110 for {(b1, c1, b2, c2)}")
                    if total > max_weight:
                        max_weight = total
    require(max_weight == 110, f"Expected exact max weight 110, got {max_weight}")

    # 2. Exhaustive 3-cluster parity matching table (chooseCrossSigns)
    def choose_cross_signs(m01: int, m02: int, m12: int):
        if m01 % 2 == 0:
            if m02 % 2 == 0:
                return (0, 0, 0) if m12 % 2 == 0 else (0, 0, 1)
            return (0, 1, 0) if m12 % 2 == 0 else (0, 1, -1)
        if m02 % 2 == 0:
            return (1, 0, 0) if m12 % 2 == 0 else (1, 0, 1)
        return (1, -1, 0) if m12 % 2 == 0 else (1, -1, 1)

    for m01 in range(4):
        for m02 in range(4):
            for m12 in range(4):
                s01, s02, s12 = choose_cross_signs(m01, m02, m12)
                for s, m in ((s01, m01), (s02, m02), (s12, m12)):
                    require(s in (-1, 0, 1), "Bad cross sign")
                    require((m + s) % 2 == 0, "Parity mismatch on pool")
                    if m == 0:
                        require(s == 0, "Nonzero sign on empty pool")
                sig0 = s01 + s02
                sig1 = -s01 + s12
                sig2 = -s02 - s12
                for sig, deg_sum in ((sig0, m01 + m02), (sig1, m01 + m12), (sig2, m02 + m12)):
                    require(sig in (-1, 0, 1), f"Cluster net sum {sig} outside {{-1,0,1}}")
                    require((deg_sum - sig) % 2 == 0, "Cluster parity mismatch")

    return {"max_pair_weight": max_weight, "parity_cases_checked": 64}


def verify_hakimi_orientation_matrix(
    n: int,
    adj: list[list[bool]],
    ori: list[list[bool]],
    maintained_out_deg: list[int],
    target_out: list[int],
) -> None:
    """Independently recompute every vertex out-degree directly from `ori` and verify exact orientation invariants."""
    require(
        len(adj) == n and len(ori) == n and len(maintained_out_deg) == n and len(target_out) == n,
        "Hakimi orientation matrix dimension mismatch",
    )
    for u in range(n):
        require(len(adj[u]) == n and len(ori[u]) == n, f"Hakimi matrix row dimension mismatch at {u}")
        require(not ori[u][u], f"Loop detected in orientation matrix at {u}")
        recomputed_out = sum(1 for v in range(n) if ori[u][v])
        require(
            recomputed_out == maintained_out_deg[u],
            f"Hakimi matrix recomputed out-degree != maintained out-degree at {u}: {recomputed_out} != {maintained_out_deg[u]}",
        )
        require(
            recomputed_out == target_out[u],
            f"Hakimi matrix recomputed out-degree != target out-degree at {u}: {recomputed_out} != {target_out[u]}",
        )
        require(
            maintained_out_deg[u] == target_out[u],
            f"Hakimi maintained out-degree != target out-degree at {u}: {maintained_out_deg[u]} != {target_out[u]}",
        )
        for v in range(u + 1, n):
            require(adj[u][v] == adj[v][u], f"Hakimi undirected adjacency not symmetric at ({u},{v})")
            if adj[u][v]:
                require(ori[u][v] != ori[v][u], f"Edge ({u},{v}) not singly oriented")
            else:
                require(not ori[u][v] and not ori[v][u], f"Spurious arc ({u},{v})")


def hakimi_orient(n: int, adj: list[list[bool]], target_out: list[int]) -> list[list[bool]]:
    """Constructive Hakimi augmenting-path orientation algorithm (BFS augmenting-path implementation)."""
    # Start with canonical orientation u -> v for u < v
    ori = [[False] * n for _ in range(n)]
    out_deg = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u][v]:
                ori[u][v] = True
                out_deg[u] += 1

    # Augment from excess (out_deg > target) to deficit (out_deg < target) along directed paths in ori
    while True:
        excess = [u for u in range(n) if out_deg[u] > target_out[u]]
        if not excess:
            break
        src = excess[0]
        parent = [-1] * n
        parent[src] = src
        queue = [src]
        dst = -1
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            if out_deg[u] < target_out[u]:
                dst = u
                break
            for v in range(n):
                if ori[u][v] and parent[v] == -1:
                    parent[v] = u
                    queue.append(v)
        require(dst != -1, f"Hakimi augmenting path not found from excess vertex {src}")
        # Flip directed path src -> ... -> dst
        cur = dst
        while cur != src:
            prev = parent[cur]
            require(ori[prev][cur] and not ori[cur][prev], "Corrupt path arc during Hakimi flip")
            ori[prev][cur] = False
            ori[cur][prev] = True
            out_deg[prev] -= 1
            out_deg[cur] += 1
            cur = prev

    verify_hakimi_orientation_matrix(n, adj, ori, out_deg, target_out)
    return ori


def is_k_strong(n: int, arc: list[list[bool]], k: int) -> bool:
    """Exact k-strong connectivity test via BFS on all C(n, k-1) deleted separator sets."""
    if n < k + 1:
        return False
    for deleted in itertools.combinations(range(n), k - 1):
        del_set = set(deleted)
        rem = [v for v in range(n) if v not in del_set]
        # Strong connectivity on rem: BFS forward and backward from rem[0]
        root = rem[0]
        for rev in (False, True):
            seen = {root}
            q = [root]
            idx = 0
            while idx < len(q):
                u = q[idx]
                idx += 1
                for v in rem:
                    if v not in seen and (arc[v][u] if rev else arc[u][v]):
                        seen.add(v)
                        q.append(v)
            if len(seen) != len(rem):
                return False
    return True


def verify_sharpness_exact() -> dict:
    """Verify the exact Sharpness.lean construction for all k in {1..6}, n in [k+1, 3k]."""
    pairs_checked = 0
    bf_cases = 0
    bf_oris = 0
    for k in range(1, 7):
        for n in range(k + 1, 3 * k + 1):
            d_min = (n + k - 1) // 2
            D = [[False] * n for _ in range(n)]
            if n == k + 1:
                for u in range(n):
                    for v in range(n):
                        if u != v:
                            D[u][v] = True
                for u in range(n):
                    require(sum(D[u]) >= d_min, f"Endpoint outDeg fail k={k}, n={n}")
                    require(sum(D[v][u] for v in range(n)) >= d_min, f"Endpoint inDeg fail k={k}, n={n}")
                require(n * (n - 1) < 2 * n * k, f"Endpoint edge-count fail k={k}, n={n}")
            else:
                for u in range(n):
                    for v in range(n):
                        if u == v:
                            continue
                        if u < n - 1 and v < n - 1:
                            D[u][v] = True
                        elif u == n - 1 and v < d_min:
                            D[u][v] = True
                        elif v == n - 1 and u < d_min:
                            D[u][v] = True
                for u in range(n):
                    require(sum(D[u]) >= d_min, f"Sharpness outDeg fail k={k}, n={n}")
                    require(sum(D[v][u] for v in range(n)) >= d_min, f"Sharpness inDeg fail k={k}, n={n}")
                v0_deg = sum(1 for v in range(n) if D[n - 1][v] or D[v][n - 1])
                require(v0_deg == d_min and v0_deg <= 2 * k - 1, f"Sharpness v0 obstruction fail k={k}, n={n}")

            digons = [(u, v) for u in range(n) for v in range(u + 1, n) if D[u][v] and D[v][u]]
            if len(digons) <= 10:
                for mask in range(1 << len(digons)):
                    T = [[False] * n for _ in range(n)]
                    for idx, (u, v) in enumerate(digons):
                        if (mask >> idx) & 1:
                            T[u][v] = True
                        else:
                            T[v][u] = True
                    require(not is_k_strong(n, T, k), f"Unexpected k-strong orientation for k={k}, n={n}!")
                    bf_oris += 1
                bf_cases += 1
            pairs_checked += 1
    return {
        "brute_force_cases": bf_cases,
        "brute_force_orientations": bf_oris,
        "pairs_checked": pairs_checked,
    }


def verify_hakimi_and_wall() -> dict:
    # 1. Verify constructive Hakimi on 5 structured benchmark graphs
    hakimi_cases = 0
    # Complete graphs K_m (m = 5, 7, 9) with regular target (m-1)/2
    for m in (5, 7, 9):
        adj = [[u != v for v in range(m)] for u in range(m)]
        tgt = [(m - 1) // 2] * m
        hakimi_orient(m, adj, tgt)
        hakimi_cases += 1

    # Complete bipartite K_{4,4} with non-uniform valid targets summing to 16
    n_bip = 8
    adj_bip = [[(u < 4) != (v < 4) for v in range(n_bip)] for u in range(n_bip)]
    tgt_bip = [3, 2, 1, 2, 2, 2, 2, 2]
    hakimi_orient(n_bip, adj_bip, tgt_bip)
    hakimi_cases += 1

    # 3-cluster graph with sparse cross edges (12 vertices: 3 x K_4 + 3 cross edges)
    n_cl = 12
    adj_cl = [[False] * n_cl for _ in range(n_cl)]
    for c in range(3):
        for u in range(4 * c, 4 * c + 4):
            for v in range(u + 1, 4 * c + 4):
                adj_cl[u][v] = adj_cl[v][u] = True
    for u, v in ((0, 4), (5, 8), (9, 1)):
        adj_cl[u][v] = adj_cl[v][u] = True
    # Total edges = 3*6 + 3 = 21; assign near-balanced targets summing to 21
    tgt_cl = [2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2]
    hakimi_orient(n_cl, adj_cl, tgt_cl)
    hakimi_cases += 1

    # 2. Verify concrete k-strong orientations at the exact sharp wall n = 3k + 1 (k = 1, 2, 3, 4)
    wall_cases = 0
    for k in (1, 2, 3, 4):
        n = 3 * k + 1
        d_min = (n + k - 1) // 2
        require(d_min == 2 * k, f"Expected d_min = 2k at n=3k+1, got {d_min}")
        # Construct 2k-regular circulant symmetric digraph D on n = 3k + 1 vertices by connecting
        # u to u +- 1, ..., u +- k (digon degree 2k), and orient u -> (u + j) mod n for j in {1..k}.
        D = [[False] * n for _ in range(n)]
        T = [[False] * n for _ in range(n)]
        for u in range(n):
            for j in range(1, k + 1):
                v = (u + j) % n
                D[u][v] = True
                D[v][u] = True
                T[u][v] = True
        # Check D has min semidegree 2k, T is an orientation of D, and T is k-strong!
        for u in range(n):
            require(sum(D[u]) >= d_min, f"Wall D outDeg fail k={k}")
            require(sum(D[v][u] for v in range(n)) >= d_min, f"Wall D inDeg fail k={k}")
            for v in range(n):
                if T[u][v]:
                    require(D[u][v] and not T[v][u], f"Wall orientation fail k={k}")
                if D[u][v] and D[v][u]:
                    require(T[u][v] != T[v][u], f"Wall digon orientation fail k={k}")
        require(is_k_strong(n, T, k), f"Wall orientation NOT {k}-strong at n={n}!")
        wall_cases += 1

        # Also test a genuine non-trivial mixed (asymmetric + digon) wall digraph at n = 3k + 1
        # NOT built by adding arcs to T, with exact min semidegree 2k = floor((n+k-1)/2):
        # On {0..3k-1}, place asymmetric arcs u -> (u - j) mod 3k (j=1..k) and internal digons at
        # offsets k+1..2k-1 mod 3k; join apex vertex z = 3k by digons to all 3k vertices.
        # Every u < 3k has outDeg = inDeg = 2k, z has outDeg = inDeg = 3k >= 2k, neither the
        # asymmetric-only nor the digon-only subdigraph is k-strong, and T is not a subset of T2.
        m_ring = 3 * k
        D2 = [[False] * n for _ in range(n)]
        T2 = [[False] * n for _ in range(n)]
        asym_only = [[False] * n for _ in range(n)]
        digon_only = [[False] * n for _ in range(n)]
        for u in range(m_ring):
            for j in range(1, k + 1):
                v = (u - j) % m_ring
                D2[u][v] = True
                T2[u][v] = True
                asym_only[u][v] = True
            for d in range(k + 1, 2 * k):
                v = (u + d) % m_ring
                D2[u][v] = True
                D2[v][u] = True
                if u < v:
                    T2[u][v] = True
                    digon_only[u][v] = True
        z = m_ring
        for u in range(m_ring):
            D2[z][u] = True
            D2[u][z] = True
            if u % 2 == 0:
                T2[z][u] = True
                digon_only[z][u] = True
            else:
                T2[u][z] = True
                digon_only[u][z] = True
        asym_count = 0
        digon_count = 0
        t_subset_t2 = True
        for u in range(n):
            require(not D2[u][u] and not T2[u][u], f"Wall mixed loop fail k={k}")
            require(sum(D2[u]) >= d_min, f"Wall mixed D2 outDeg fail k={k}")
            require(sum(D2[v][u] for v in range(n)) >= d_min, f"Wall mixed D2 inDeg fail k={k}")
            for v in range(n):
                if T2[u][v]:
                    require(D2[u][v] and not T2[v][u], f"Wall mixed orientation fail k={k}")
                if D2[u][v] and not D2[v][u]:
                    asym_count += 1
                    require(T2[u][v], f"Wall mixed asymmetric arc dropped k={k}")
                if u < v and D2[u][v] and D2[v][u]:
                    digon_count += 1
                    require(T2[u][v] != T2[v][u], f"Wall mixed digon orientation fail k={k}")
                if T[u][v] and not T2[u][v]:
                    t_subset_t2 = False
        require(asym_count > 0 and digon_count > 0, f"Wall mixed digraph not genuinely mixed k={k}")
        require(not t_subset_t2, f"Wall mixed T2 trivially contains T at k={k}")
        require(not is_k_strong(n, asym_only, k), f"Wall mixed asymmetric subdigraph already {k}-strong at n={n}")
        require(not is_k_strong(n, digon_only, k), f"Wall mixed digon subdigraph already {k}-strong at n={n}")
        require(is_k_strong(n, T2, k), f"Wall mixed orientation NOT {k}-strong at n={n}!")
        wall_cases += 1

    return {"hakimi_benchmarks": hakimi_cases, "wall_kstrong_cases": wall_cases}


def main() -> None:
    parser = argparse.ArgumentParser(description="Independent zero-float Python verifier for KStrongThresholdCert")
    parser.add_argument("--constants", type=str, default=None, help="Path to Lean-evaluated PrintConstants.lean output (required in certification mode)")
    parser.add_argument("--self-test", action="store_true", help="Run offline self-test with built-in constants (emits mode=self_test)")
    parser.add_argument("--receipt", type=str, default=None, help="Path to write canonical JSON receipt")
    args = parser.parse_args()

    consts = verify_constants(args.constants, args.self_test)
    ineq = verify_exact_inequalities(consts)
    tables = verify_fin8_and_parity_tables()
    sharp = verify_sharpness_exact()
    hw = verify_hakimi_and_wall()

    mode_str = "self_test" if args.self_test else "certification"
    receipt = {
        "verifier": "python_stdlib_zero_float",
        "mode": mode_str,
        "status": "PASS",
        "constants": consts,
        "exact_inequalities": ineq,
        "fin8_and_parity_tables": tables,
        "sharpness_small_orders": sharp,
        "hakimi_and_wall_checks": hw,
    }
    canon = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if args.receipt:
        os.makedirs(os.path.dirname(os.path.abspath(args.receipt)), exist_ok=True)
        with open(args.receipt, "w", encoding="utf-8", newline="\n") as f:
            f.write(canon)
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    print(f"PYTHON_VERIFIER_OK: {ineq['checks_passed']} exact inequalities, "
          f"{hw['hakimi_benchmarks']} Hakimi benchmarks, {hw['wall_kstrong_cases']} wall k-strong checks, "
          f"receipt_sha256={digest[:16]}")


if __name__ == "__main__":
    main()

// Copyright (c) 2026 Anders Houlberg. All rights reserved.
// Released under MIT license as described in the file LICENSE.
//
// Independent zero-float C++17 computational verifier for KStrongThresholdCert.
// Uses exact arbitrary-precision BigInt arithmetic only (ZERO floating-point types)
// to independently cross-check 19 concrete inequalities, Fin 8 / parity tables,
// finite-order sharpness counterexamples, and concrete Hakimi / wall benchmarks
// supporting the machine-checked Lean 4.36.0 proof.

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

void require(bool cond, const std::string& msg) {
    if (!cond) {
        throw std::runtime_error(msg);
    }
}

// Exact non-negative arbitrary-precision integer in base 10^9 (zero floating point).
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    std::vector<uint32_t> d; // little-endian limbs

    BigInt(uint64_t v = 0) {
        while (v > 0) {
            d.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }

    void trim() {
        while (!d.empty() && d.back() == 0) {
            d.pop_back();
        }
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) {
            return a.d.size() < b.d.size() ? -1 : 1;
        }
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) {
                return a.d[i] < b.d[i] ? -1 : 1;
            }
        }
        return 0;
    }

    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }

    static BigInt mul(const BigInt& a, const BigInt& b) {
        if (a.d.empty() || b.d.empty()) return BigInt(0);
        BigInt res;
        res.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = res.d[i + j] + static_cast<uint64_t>(a.d[i]) * b.d[j] + carry;
                res.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + b.d.size();
            while (carry > 0) {
                uint64_t cur = res.d[k] + carry;
                res.d[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        res.trim();
        return res;
    }

    static BigInt pow(BigInt base, uint64_t exp) {
        BigInt res(1);
        while (exp > 0) {
            if (exp & 1ULL) res = mul(res, base);
            exp >>= 1ULL;
            if (exp > 0) base = mul(base, base);
        }
        return res;
    }

    // Exact bit length of a non-negative BigInt (computed via repeated division by 2^30).
    uint64_t bit_length() const {
        BigInt tmp = *this;
        uint64_t bits = 0;
        while (!tmp.d.empty()) {
            if (tmp.d.size() == 1) {
                uint32_t x = tmp.d[0];
                while (x > 0) {
                    x >>= 1U;
                    ++bits;
                }
                break;
            }
            // Divide tmp by 2^30 (1073741824)
            constexpr uint64_t DIV = (1ULL << 30);
            uint64_t rem = 0;
            for (size_t i = tmp.d.size(); i-- > 0;) {
                uint64_t cur = rem * BASE + tmp.d[i];
                tmp.d[i] = static_cast<uint32_t>(cur / DIV);
                rem = cur % DIV;
            }
            tmp.trim();
            bits += 30;
        }
        return bits;
    }
};

std::string trim_ascii_space_tab(const std::string& s) {
    size_t a = 0;
    while (a < s.size() && (s[a] == ' ' || s[a] == '\t')) ++a;
    size_t b = s.size();
    while (b > a && (s[b - 1] == ' ' || s[b - 1] == '\t')) --b;
    return s.substr(a, b - a);
}

std::map<std::string, uint64_t> expected_constants() {
    return {
        {"C_reg1", 8ULL},
        {"C_reg2", 13ULL},
        {"K_part", 3000ULL},
        {"Lambda_reg1", 2ULL},
        {"Lambda_reg2", 4ULL},
        {"R_reg1", 23ULL},
        {"R_reg2", 44ULL},
        {"T_disagree", 48ULL},
        {"n0_threshold", 1000000000ULL},
    };
}

std::map<std::string, uint64_t> verify_constants(const std::string& path, bool self_test) {
    auto exp = expected_constants();
    if (self_test) {
        require(path.empty(), "--self-test cannot be combined with --constants");
        return exp;
    }
    require(!trim_ascii_space_tab(path).empty(),
            "--constants <path> is required in certification mode (use --self-test for offline mode)");
    std::ifstream ifs(path, std::ios::binary);
    require(ifs.is_open(), "Cannot open constants file: " + path);
    std::string content((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    require(!ifs.bad(), "I/O error reading constants file: " + path);
    for (unsigned char b : content) {
        require(b < 0x80U, "Non-ASCII byte in constants file (non-integer/invalid ASCII)");
        require(b == 0x09U || b == 0x0AU || b == 0x0DU || (b >= 0x20U && b <= 0x7EU),
                "Forbidden ASCII control byte in constants file");
    }
    std::map<std::string, uint64_t> parsed;
    size_t pos = 0;
    while (pos < content.size()) {
        size_t nl = content.find('\n', pos);
        std::string raw_line = (nl == std::string::npos)
            ? content.substr(pos)
            : content.substr(pos, nl - pos);
        pos = (nl == std::string::npos) ? content.size() : nl + 1;
        if (!raw_line.empty() && raw_line.back() == '\r') {
            raw_line.pop_back();
        }
        require(raw_line.find('\r') == std::string::npos,
                "Stray carriage return in constants file");
        std::string line = trim_ascii_space_tab(raw_line);
        if (line.empty()) continue;
        auto eq = line.find('=');
        require(eq != std::string::npos, "Malformed constant export line: " + line);
        std::string k = trim_ascii_space_tab(line.substr(0, eq));
        std::string v = trim_ascii_space_tab(line.substr(eq + 1));
        require(!k.empty() && !v.empty(), "Empty key or value in line: " + line);
        require(parsed.find(k) == parsed.end(), "Duplicate constant key: " + k);
        for (char ch : v) {
            require(ch >= '0' && ch <= '9',
                    "Non-integer constant value for " + k + ": " + v);
        }
        uint64_t val = 0;
        for (char ch : v) {
            uint64_t digit = static_cast<uint64_t>(ch - '0');
            require(val <= (UINT64_MAX - digit) / 10ULL, "Integer overflow parsing " + k);
            val = val * 10ULL + digit;
        }
        parsed[k] = val;
    }
    require(parsed.size() == exp.size(), "Constant key count mismatch");
    for (const auto& kv : exp) {
        auto it = parsed.find(kv.first);
        require(it != parsed.end(), "Missing constant key: " + kv.first);
        require(it->second == kv.second, "Constant mismatch for " + kv.first);
    }
    require(parsed["R_reg1"] == (parsed["C_reg1"] - 1ULL) + 8ULL * parsed["Lambda_reg1"],
            "R_reg1 formula mismatch");
    require(parsed["R_reg2"] == (parsed["C_reg2"] - 1ULL) + 8ULL * parsed["Lambda_reg2"],
            "R_reg2 formula mismatch");
    require(3ULL * (parsed["C_reg2"] - 2ULL) < parsed["T_disagree"],
            "Small-side disagreement gap violated");
    return parsed;
}

std::vector<std::string> verify_exact_inequalities(const std::map<std::string, uint64_t>& c) {
    uint64_t n0 = c.at("n0_threshold");
    uint64_t K = c.at("K_part");
    uint64_t C1 = c.at("C_reg1");
    uint64_t R1 = c.at("R_reg1");
    uint64_t R2 = c.at("R_reg2");
    uint64_t T_dis = c.at("T_disagree");

    std::vector<std::string> checks;
    auto check_ratio = [&](const std::string& name, bool ok) {
        require(ok, "Base ratio inequality failed: " + name);
        checks.push_back(name);
    };

    check_ratio("step_16_11", BigInt::mul(BigInt(2), BigInt::pow(BigInt(11), 2)) <= BigInt::pow(BigInt(16), 2));
    check_ratio("step_8_5", BigInt::mul(BigInt(2), BigInt::pow(BigInt(5), 2)) <= BigInt::pow(BigInt(8), 2));
    check_ratio("step_64_55", BigInt::mul(BigInt(2), BigInt::pow(BigInt(55), 5)) <= BigInt::pow(BigInt(64), 5));
    check_ratio("step_343_250", BigInt::mul(BigInt(2), BigInt::pow(BigInt(250), 3)) <= BigInt::pow(BigInt(343), 3));
    check_ratio("step_4096_1875", BigInt(2ULL * 1875ULL) <= BigInt(4096ULL));
    check_ratio("pow_101_120_ge",
                BigInt::mul(BigInt(343), BigInt::pow(BigInt(100), 120)) <=
                BigInt::mul(BigInt(125), BigInt::pow(BigInt(101), 120)));
    check_ratio("small_hakimi_divisor", 1668ULL * 2500ULL <= 3ULL * 1400000ULL);
    check_ratio("small_hakimi_B834", 25ULL * 100ULL <= 834ULL * 3ULL);
    {
        uint64_t lhs_res = 32ULL * 5764801ULL; // 32 * 7^8
        uint64_t rhs_res = 11ULL * 16777216ULL; // 11 * 8^8
        require(BigInt::pow(BigInt(7), 8) == BigInt(5764801ULL), "7^8 mismatch");
        require(BigInt::pow(BigInt(8), 8) == BigInt(16777216ULL), "8^8 mismatch");
        check_ratio("reservoir_conversion_32_7_8",
                    lhs_res <= rhs_res && (rhs_res - lhs_res == 75744ULL));
    }

    auto check_poly_div = [&](const std::string& name, uint64_t div_c, uint64_t B, uint64_t D,
                              uint64_t aB, uint64_t ac, uint64_t aq) {
        uint64_t Q0 = n0 / div_c;
        require(Q0 >= 1ULL, name + ": Q0 < 1");
        require(2ULL * D <= Q0, name + ": 2*D > Q0");
        require(B < (1ULL << aB), name + ": B >= 2^aB");
        require(2ULL * div_c < (1ULL << ac), name + ": 2*c >= 2^ac");
        require(Q0 < (1ULL << aq), name + ": Q0 >= 2^aq");
        require(aB + (ac + aq) * D <= Q0, name + ": exponent bound failed");
        BigInt lhs = BigInt::mul(BigInt(B), BigInt::pow(BigInt(n0), D));
        require(lhs.bit_length() <= Q0, name + ": direct bit_length check failed at n0");
        checks.push_back(name);
    };

    check_poly_div("reg1_vertex_tail", 125000ULL, 8ULL, 1ULL, 4ULL, 19ULL, 13ULL);
    uint64_t reg1_low_exp = 2ULL + C1 + 2ULL * R1;
    require(reg1_low_exp + 1ULL < 64ULL, "reg1_low_cuts exponent overflow");
    check_poly_div("reg1_low_cuts", 100000ULL, 1ULL << reg1_low_exp, 2ULL * R1 + 2ULL, reg1_low_exp + 1ULL, 18ULL, 14ULL);
    require((n0 / 100000ULL) <= (n0 / 3ULL), "reg1_low_cuts divisor monotonicity failed");
    check_poly_div("reg2_hakimi_small", 1400000ULL, 120ULL, 8ULL, 7ULL, 22ULL, 10ULL);
    check_poly_div("reg2_hakimi_large", 3ULL, 120ULL, 6ULL, 7ULL, 3ULL, 29ULL);
    check_poly_div("reg2_mid_cuts", 1ULL, 8ULL, 6ULL, 4ULL, 2ULL, 30ULL);
    check_poly_div("reg2_low_cuts", 7ULL, 1ULL, 8ULL + 2ULL * R2, 1ULL, 4ULL, 28ULL);
    require(3ULL + 2ULL * R2 + (n0 / 7ULL) <= n0 / 6ULL, "reg2_low_cuts margin failed");
    check_poly_div("reg2_pair_disagree", 21ULL, 1ULL, 8ULL, 1ULL, 6ULL, 26ULL);
    require(3ULL + T_dis + (n0 / 21ULL) <= n0 / 20ULL, "reg2_pair_disagree margin failed");

    require(BigInt::pow(BigInt(2ULL * K * n0 + 1ULL), 3) <= BigInt::pow(BigInt(n0), 6),
            "Event H overhead (2Kn+1)^3 <= n^6 failed");
    checks.push_back("event_H_overhead_n6");

    std::vector<uint64_t> grid;
    for (uint64_t m = 1; m <= 60; ++m) grid.push_back(m);
    grid.push_back(250);
    grid.push_back(834);
    for (uint64_t M : grid) {
        uint64_t P = M + 1;
        uint64_t Q = M;
        BigInt lhs = BigInt::mul(BigInt::pow(BigInt(P * P + Q * Q), M), BigInt(Q * (2ULL * M + 1ULL)));
        BigInt rhs = BigInt::mul(BigInt::pow(BigInt(2ULL * P * Q), M), BigInt(P * (2ULL * M)));
        require(lhs <= rhs, "universal_block_mgf failed at M=" + std::to_string(M));
    }
    checks.push_back("universal_block_mgf_grid");

    for (uint64_t B : grid) {
        uint64_t P = B + 1;
        uint64_t Q = B;
        uint64_t rhs_coord = 4ULL * (P * P + Q * Q);
        for (int dist_kind = 0; dist_kind < 2; ++dist_kind) {
            for (int flip : {1, -1}) {
                uint64_t total = 0;
                for (int x = 0; x < 8; ++x) {
                    int s = (dist_kind == 0)
                        ? (x < 4 ? 1 : -1)
                        : (x < 2 ? 0 : (x < 5 ? 1 : -1));
                    s *= flip;
                    if (s == 1) total += P * P;
                    else if (s == 0) total += P * Q;
                    else total += Q * Q;
                }
                require(total <= rhs_coord, "signed_single_coord_mgf_table failed at B=" + std::to_string(B));
            }
        }
    }
    checks.push_back("signed_single_coord_mgf_table");
    return checks;
}

struct TableResult {
    int max_pair_weight;
    int parity_cases_checked;
};

TableResult verify_fin8_and_parity_tables() {
    int max_weight = 0;
    for (int b1 = 0; b1 < 2; ++b1) {
        for (int c1 = 0; c1 < 2; ++c1) {
            for (int b2 = 0; b2 < 2; ++b2) {
                for (int c2 = 0; c2 < 2; ++c2) {
                    int total = 0;
                    for (int x = 0; x < 8; ++x) {
                        int s1 = c1 ? (x < 4 ? 1 : -1) : (x >= 2 && x < 5 ? 1 : (x >= 5 ? -1 : 0));
                        if (!b1) s1 = -s1;
                        for (int y = 0; y < 8; ++y) {
                            int s2 = c2 ? (y < 4 ? 1 : -1) : (y >= 2 && y < 5 ? 1 : (y >= 5 ? -1 : 0));
                            if (!b2) s2 = -s2;
                            bool disagree = (s1 == 1 && s2 == -1) || (s1 == -1 && s2 == 1);
                            total += disagree ? 1 : 2;
                        }
                    }
                    require(total <= 110, "Pair disagreement weight exceeded 110");
                    if (total > max_weight) max_weight = total;
                }
            }
        }
    }
    require(max_weight == 110, "Expected exact max weight 110");

    auto choose_cross = [](int m01, int m02, int m12, int& s01, int& s02, int& s12) {
        if (m01 % 2 == 0) {
            if (m02 % 2 == 0) {
                s01 = 0; s02 = 0; s12 = (m12 % 2 == 0) ? 0 : 1;
            } else {
                s01 = 0; s02 = 1; s12 = (m12 % 2 == 0) ? 0 : -1;
            }
        } else if (m02 % 2 == 0) {
            s01 = 1; s02 = 0; s12 = (m12 % 2 == 0) ? 0 : 1;
        } else {
            s01 = 1; s02 = -1; s12 = (m12 % 2 == 0) ? 0 : 1;
        }
    };

    int parity_cases = 0;
    for (int m01 = 0; m01 < 4; ++m01) {
        for (int m02 = 0; m02 < 4; ++m02) {
            for (int m12 = 0; m12 < 4; ++m12) {
                int s01, s02, s12;
                choose_cross(m01, m02, m12, s01, s02, s12);
                int ss[3] = {s01, s02, s12};
                int ms[3] = {m01, m02, m12};
                for (int i = 0; i < 3; ++i) {
                    require(ss[i] >= -1 && ss[i] <= 1, "Bad cross sign");
                    require(((ms[i] + ss[i]) % 2 + 2) % 2 == 0, "Pool parity mismatch");
                    if (ms[i] == 0) require(ss[i] == 0, "Nonzero sign on empty pool");
                }
                int sig[3] = {s01 + s02, -s01 + s12, -s02 - s12};
                int deg[3] = {m01 + m02, m01 + m12, m02 + m12};
                for (int i = 0; i < 3; ++i) {
                    require(sig[i] >= -1 && sig[i] <= 1, "Cluster net sum out of {-1,0,1}");
                    require(((deg[i] - sig[i]) % 2 + 2) % 2 == 0, "Cluster parity mismatch");
                }
                ++parity_cases;
            }
        }
    }
    return {max_weight, parity_cases};
}

bool is_k_strong(int n, const std::vector<std::vector<bool>>& arc, int k) {
    if (n < k + 1) return false;
    int r = k - 1;
    std::vector<int> comb(r);
    for (int i = 0; i < r; ++i) comb[i] = i;

    auto check_deleted = [&](const std::vector<bool>& del) -> bool {
        int root = -1;
        int rem_count = 0;
        for (int v = 0; v < n; ++v) {
            if (!del[v]) {
                if (root == -1) root = v;
                ++rem_count;
            }
        }
        for (int rev = 0; rev < 2; ++rev) {
            std::vector<bool> seen(n, false);
            std::queue<int> q;
            seen[root] = true;
            q.push(root);
            int cnt = 1;
            while (!q.empty()) {
                int u = q.front();
                q.pop();
                for (int v = 0; v < n; ++v) {
                    if (!del[v] && !seen[v] && (rev ? arc[v][u] : arc[u][v])) {
                        seen[v] = true;
                        q.push(v);
                        ++cnt;
                    }
                }
            }
            if (cnt != rem_count) return false;
        }
        return true;
    };

    if (r == 0) {
        std::vector<bool> del(n, false);
        return check_deleted(del);
    }
    while (true) {
        std::vector<bool> del(n, false);
        for (int x : comb) del[x] = true;
        if (!check_deleted(del)) return false;
        int i = r - 1;
        while (i >= 0 && comb[i] == n - r + i) --i;
        if (i < 0) break;
        ++comb[i];
        for (int j = i + 1; j < r; ++j) comb[j] = comb[j - 1] + 1;
    }
    return true;
}

struct SharpnessResult {
    int pairs_checked;
    int brute_force_cases;
    int brute_force_orientations;
};

SharpnessResult verify_sharpness_exact() {
    int pairs_checked = 0;
    int bf_cases = 0;
    int bf_oris = 0;
    for (int k = 1; k <= 6; ++k) {
        for (int n = k + 1; n <= 3 * k; ++n) {
            int d_min = (n + k - 1) / 2;
            std::vector<std::vector<bool>> D(n, std::vector<bool>(n, false));
            if (n == k + 1) {
                for (int u = 0; u < n; ++u) {
                    for (int v = 0; v < n; ++v) {
                        if (u != v) D[u][v] = true;
                    }
                }
                for (int u = 0; u < n; ++u) {
                    int out_d = 0, in_d = 0;
                    for (int v = 0; v < n; ++v) {
                        if (D[u][v]) ++out_d;
                        if (D[v][u]) ++in_d;
                    }
                    require(out_d >= d_min && in_d >= d_min, "Sharpness endpoint semidegree fail");
                }
                require(n * (n - 1) < 2 * n * k, "Sharpness endpoint edge-count fail");
            } else {
                // Exact Sharpness.lean construction: K_{n-1}^* plus v0 = n-1 with d_min digons to 0..d_min-1
                for (int u = 0; u < n; ++u) {
                    for (int v = 0; v < n; ++v) {
                        if (u == v) continue;
                        if (u < n - 1 && v < n - 1) D[u][v] = true;
                        else if (u == n - 1 && v < d_min) D[u][v] = true;
                        else if (v == n - 1 && u < d_min) D[u][v] = true;
                    }
                }
                for (int u = 0; u < n; ++u) {
                    int out_d = 0, in_d = 0;
                    for (int v = 0; v < n; ++v) {
                        if (D[u][v]) ++out_d;
                        if (D[v][u]) ++in_d;
                    }
                    require(out_d >= d_min && in_d >= d_min, "Sharpness semidegree fail");
                }
                int v0_deg = 0;
                for (int v = 0; v < n; ++v) {
                    if (D[n - 1][v] || D[v][n - 1]) ++v0_deg;
                }
                require(v0_deg == d_min && v0_deg <= 2 * k - 1, "Sharpness v0 obstruction fail");
            }

            // Brute-force check ALL 2^|E| orientations for small graphs (<= 10 digons)
            std::vector<std::pair<int, int>> digons;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (D[u][v] && D[v][u]) digons.push_back({u, v});
                }
            }
            if (digons.size() <= 10) {
                int total_masks = 1 << digons.size();
                for (int mask = 0; mask < total_masks; ++mask) {
                    std::vector<std::vector<bool>> T(n, std::vector<bool>(n, false));
                    for (size_t e = 0; e < digons.size(); ++e) {
                        int u = digons[e].first;
                        int v = digons[e].second;
                        if ((mask >> e) & 1) T[u][v] = true;
                        else T[v][u] = true;
                    }
                    require(!is_k_strong(n, T, k), "Unexpected k-strong orientation in sharpness counterexample!");
                    ++bf_oris;
                }
                ++bf_cases;
            }
            ++pairs_checked;
        }
    }
    return {pairs_checked, bf_cases, bf_oris};
}

void verify_hakimi_orientation_matrix(
    int n,
    const std::vector<std::vector<bool>>& adj,
    const std::vector<std::vector<bool>>& ori,
    const std::vector<int>& maintained_out_deg,
    const std::vector<int>& target_out) {
    require(static_cast<int>(adj.size()) == n && static_cast<int>(ori.size()) == n &&
            static_cast<int>(maintained_out_deg.size()) == n &&
            static_cast<int>(target_out.size()) == n,
            "Hakimi orientation matrix dimension mismatch");
    for (int u = 0; u < n; ++u) {
        require(static_cast<int>(adj[u].size()) == n && static_cast<int>(ori[u].size()) == n,
                "Hakimi orientation matrix row dimension mismatch");
        require(!ori[u][u], "Hakimi loop detected in orientation matrix");
        int recomputed_out = 0;
        for (int v = 0; v < n; ++v) {
            if (ori[u][v]) ++recomputed_out;
        }
        require(recomputed_out == maintained_out_deg[u],
                "Hakimi matrix recomputed out-degree != maintained out-degree");
        require(recomputed_out == target_out[u],
                "Hakimi matrix recomputed out-degree != target out-degree");
        require(maintained_out_deg[u] == target_out[u],
                "Hakimi maintained out-degree != target out-degree");
        for (int v = u + 1; v < n; ++v) {
            require(adj[u][v] == adj[v][u], "Hakimi undirected adjacency not symmetric");
            if (adj[u][v]) require(ori[u][v] != ori[v][u], "Edge not singly oriented");
            else require(!ori[u][v] && !ori[v][u], "Spurious arc");
        }
    }
}

void hakimi_orient(int n, const std::vector<std::vector<bool>>& adj, const std::vector<int>& target_out) {
    std::vector<std::vector<bool>> ori(n, std::vector<bool>(n, false));
    std::vector<int> out_deg(n, 0);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (adj[u][v]) {
                ori[u][v] = true;
                ++out_deg[u];
            }
        }
    }
    while (true) {
        int src = -1;
        for (int u = 0; u < n; ++u) {
            if (out_deg[u] > target_out[u]) {
                src = u;
                break;
            }
        }
        if (src == -1) break;
        std::vector<int> parent(n, -1);
        parent[src] = src;
        std::queue<int> q;
        q.push(src);
        int dst = -1;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            if (out_deg[u] < target_out[u]) {
                dst = u;
                break;
            }
            for (int v = 0; v < n; ++v) {
                if (ori[u][v] && parent[v] == -1) {
                    parent[v] = u;
                    q.push(v);
                }
            }
        }
        require(dst != -1, "Hakimi augmenting path not found");
        int cur = dst;
        while (cur != src) {
            int prev = parent[cur];
            require(ori[prev][cur] && !ori[cur][prev], "Corrupt path arc during Hakimi flip");
            ori[prev][cur] = false;
            ori[cur][prev] = true;
            --out_deg[prev];
            ++out_deg[cur];
            cur = prev;
        }
    }
    verify_hakimi_orientation_matrix(n, adj, ori, out_deg, target_out);
}

struct HWResult {
    int hakimi_benchmarks;
    int wall_kstrong_cases;
};

HWResult verify_hakimi_and_wall() {
    int hakimi_cases = 0;
    for (int m : {5, 7, 9}) {
        std::vector<std::vector<bool>> adj(m, std::vector<bool>(m, false));
        for (int u = 0; u < m; ++u)
            for (int v = 0; v < m; ++v)
                if (u != v) adj[u][v] = true;
        hakimi_orient(m, adj, std::vector<int>(m, (m - 1) / 2));
        ++hakimi_cases;
    }
    {
        int n_bip = 8;
        std::vector<std::vector<bool>> adj(n_bip, std::vector<bool>(n_bip, false));
        for (int u = 0; u < n_bip; ++u)
            for (int v = 0; v < n_bip; ++v)
                if ((u < 4) != (v < 4)) adj[u][v] = true;
        hakimi_orient(n_bip, adj, {3, 2, 1, 2, 2, 2, 2, 2});
        ++hakimi_cases;
    }
    {
        int n_cl = 12;
        std::vector<std::vector<bool>> adj(n_cl, std::vector<bool>(n_cl, false));
        for (int c = 0; c < 3; ++c)
            for (int u = 4 * c; u < 4 * c + 4; ++u)
                for (int v = u + 1; v < 4 * c + 4; ++v)
                    adj[u][v] = adj[v][u] = true;
        std::pair<int, int> cross[3] = {{0, 4}, {5, 8}, {9, 1}};
        for (auto e : cross) adj[e.first][e.second] = adj[e.second][e.first] = true;
        hakimi_orient(n_cl, adj, {2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2});
        ++hakimi_cases;
    }

    int wall_cases = 0;
    for (int k = 1; k <= 4; ++k) {
        int n = 3 * k + 1;
        int d_min = (n + k - 1) / 2;
        require(d_min == 2 * k, "Expected d_min = 2k at n = 3k + 1");
        std::vector<std::vector<bool>> D(n, std::vector<bool>(n, false));
        std::vector<std::vector<bool>> T(n, std::vector<bool>(n, false));
        for (int u = 0; u < n; ++u) {
            for (int j = 1; j <= k; ++j) {
                int v = (u + j) % n;
                D[u][v] = D[v][u] = true;
                T[u][v] = true;
            }
        }
        for (int u = 0; u < n; ++u) {
            int out_d = 0, in_d = 0;
            for (int v = 0; v < n; ++v) {
                if (D[u][v]) ++out_d;
                if (D[v][u]) ++in_d;
                if (T[u][v]) require(D[u][v] && !T[v][u], "Wall orientation fail");
                if (D[u][v] && D[v][u]) require(T[u][v] != T[v][u], "Wall digon orientation fail");
            }
            require(out_d >= d_min && in_d >= d_min, "Wall semidegree fail");
        }
        require(is_k_strong(n, T, k), "Wall orientation not k-strong");
        ++wall_cases;

        int m_ring = 3 * k;
        std::vector<std::vector<bool>> D2(n, std::vector<bool>(n, false));
        std::vector<std::vector<bool>> T2(n, std::vector<bool>(n, false));
        std::vector<std::vector<bool>> asym_only(n, std::vector<bool>(n, false));
        std::vector<std::vector<bool>> digon_only(n, std::vector<bool>(n, false));
        for (int u = 0; u < m_ring; ++u) {
            for (int j = 1; j <= k; ++j) {
                int v = (u - j + m_ring) % m_ring;
                D2[u][v] = true;
                T2[u][v] = true;
                asym_only[u][v] = true;
            }
            for (int d = k + 1; d < 2 * k; ++d) {
                int v = (u + d) % m_ring;
                D2[u][v] = D2[v][u] = true;
                if (u < v) {
                    T2[u][v] = true;
                    digon_only[u][v] = true;
                }
            }
        }
        int z = m_ring;
        for (int u = 0; u < m_ring; ++u) {
            D2[z][u] = D2[u][z] = true;
            if (u % 2 == 0) {
                T2[z][u] = true;
                digon_only[z][u] = true;
            } else {
                T2[u][z] = true;
                digon_only[u][z] = true;
            }
        }
        int asym_count = 0, digon_count = 0;
        bool t_subset_t2 = true;
        for (int u = 0; u < n; ++u) {
            require(!D2[u][u] && !T2[u][u], "Wall mixed loop fail");
            int out_d = 0, in_d = 0;
            for (int v = 0; v < n; ++v) {
                if (D2[u][v]) ++out_d;
                if (D2[v][u]) ++in_d;
                if (T2[u][v]) require(D2[u][v] && !T2[v][u], "Wall mixed orientation fail");
                if (D2[u][v] && !D2[v][u]) {
                    ++asym_count;
                    require(T2[u][v], "Wall mixed asymmetric arc dropped");
                }
                if (u < v && D2[u][v] && D2[v][u]) {
                    ++digon_count;
                    require(T2[u][v] != T2[v][u], "Wall mixed digon orientation fail");
                }
                if (T[u][v] && !T2[u][v]) t_subset_t2 = false;
            }
            require(out_d >= d_min && in_d >= d_min, "Wall mixed semidegree fail");
        }
        require(asym_count > 0 && digon_count > 0, "Wall mixed digraph not genuinely mixed");
        require(!t_subset_t2, "Wall mixed T2 trivially contains T");
        require(!is_k_strong(n, asym_only, k), "Wall mixed asymmetric subdigraph already k-strong");
        require(!is_k_strong(n, digon_only, k), "Wall mixed digon subdigraph already k-strong");
        require(is_k_strong(n, T2, k), "Wall mixed orientation not k-strong");
        ++wall_cases;
    }
    return {hakimi_cases, wall_cases};
}

} // namespace

int main(int argc, char** argv) {
    try {
        std::string constants_path;
        bool has_constants_flag = false;
        bool self_test = false;
        std::string receipt_path;
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--constants") {
                require(i + 1 < argc, "--constants requires a path");
                constants_path = argv[++i];
                has_constants_flag = true;
            } else if (arg == "--self-test") {
                self_test = true;
            } else if (arg == "--receipt") {
                require(i + 1 < argc, "--receipt requires a path");
                receipt_path = argv[++i];
            } else {
                throw std::runtime_error("Unknown argument: " + arg);
            }
        }
        if (self_test) {
            require(!has_constants_flag, "--self-test cannot be combined with --constants");
        }

        auto consts = verify_constants(constants_path, self_test);
        auto ineq_names = verify_exact_inequalities(consts);
        auto tables = verify_fin8_and_parity_tables();
        auto sharp = verify_sharpness_exact();
        auto hw = verify_hakimi_and_wall();

        std::string mode_str = self_test ? "self_test" : "certification";
        std::ostringstream oss;
        oss << "{\n";
        oss << "  \"constants\": {\n";
        size_t idx = 0;
        for (const auto& kv : consts) {
            oss << "    \"" << kv.first << "\": " << kv.second
                << (++idx < consts.size() ? ",\n" : "\n");
        }
        oss << "  },\n";
        oss << "  \"exact_inequalities\": {\n";
        oss << "    \"check_names\": [\n";
        for (size_t i = 0; i < ineq_names.size(); ++i) {
            oss << "      \"" << ineq_names[i] << "\""
                << (i + 1 < ineq_names.size() ? ",\n" : "\n");
        }
        oss << "    ],\n";
        oss << "    \"checks_passed\": " << ineq_names.size() << "\n";
        oss << "  },\n";
        oss << "  \"fin8_and_parity_tables\": {\n";
        oss << "    \"max_pair_weight\": " << tables.max_pair_weight << ",\n";
        oss << "    \"parity_cases_checked\": " << tables.parity_cases_checked << "\n";
        oss << "  },\n";
        oss << "  \"hakimi_and_wall_checks\": {\n";
        oss << "    \"hakimi_benchmarks\": " << hw.hakimi_benchmarks << ",\n";
        oss << "    \"wall_kstrong_cases\": " << hw.wall_kstrong_cases << "\n";
        oss << "  },\n";
        oss << "  \"mode\": \"" << mode_str << "\",\n";
        oss << "  \"sharpness_small_orders\": {\n";
        oss << "    \"brute_force_cases\": " << sharp.brute_force_cases << ",\n";
        oss << "    \"brute_force_orientations\": " << sharp.brute_force_orientations << ",\n";
        oss << "    \"pairs_checked\": " << sharp.pairs_checked << "\n";
        oss << "  },\n";
        oss << "  \"status\": \"PASS\",\n";
        oss << "  \"verifier\": \"cpp17_zero_float\"\n";
        oss << "}\n";

        if (!receipt_path.empty()) {
            std::ofstream ofs(receipt_path, std::ios::binary);
            require(ofs.is_open(), "Cannot write receipt: " + receipt_path);
            ofs << oss.str();
            require(ofs.good(), "Failed writing receipt: " + receipt_path);
        }

        std::cout << "CPP17_VERIFIER_OK: " << ineq_names.size() << " exact inequalities, "
                  << sharp.pairs_checked << " sharpness pairs ("
                  << sharp.brute_force_cases << " brute-force, "
                  << sharp.brute_force_orientations << " orientations), "
                  << hw.hakimi_benchmarks << " Hakimi benchmarks, "
                  << hw.wall_kstrong_cases << " wall k-strong checks\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "CPP17_VERIFIER_FAIL: " << ex.what() << "\n";
        return 1;
    }
}

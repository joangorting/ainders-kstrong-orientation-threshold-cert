# Exact Sharp Threshold ($n \ge 3k + 1$) for $k$-Strong Orientations of Digraphs under Minimum Semidegree $\delta^0(D) \ge \lfloor(n+k-1)/2\rfloor$

**Author:** Anders Houlberg (`anders@ainders.dk`, ORCID `0009-0001-5943-3957`, Ainders Math Lab, Copenhagen, Denmark)  
**License:** MIT (see `LICENSE`)

## Main Results

This self-contained verification bundle provides a complete, end-to-end **Pure Zero-Mathlib Lean 4.36.0** formalization and publication manuscript proving the exact sharp order threshold $n \ge 3k+1$ for the semidegree condition of Bang-Jensen and Wei (`arXiv:2609.36551v1`, Proposition 3.2, who proved that for every fixed $\alpha \in (0, \alpha_0)$ with $\alpha_0 = 0.094882\dots$ there exists $n_0 = n_0(\alpha)$ such that the bound holds for $n \ge n_0(\alpha)$ and $1 \le k \le \alpha n$):

1. **Main Existence Theorem (`KStrongThresholdCert.exact_k_strong_orientation_threshold`):**
   Uniformly for all integers $n \ge n_0 = 10^9$ and every integer $k \ge 1$ with $n \ge 3k + 1$, every $n$-vertex loopless digraph $D$ with minimum semidegree $\delta^0(D) \ge \lfloor(n+k-1)/2\rfloor$ admits a $k$-strong orientation $T$.
2. **Unconditional Sharpness (`KStrongThresholdCert.sharpness_counterexample_full`):**
   For every integer $k \ge 1$ and every $k + 1 \le n \le 3k$, there exists an $n$-vertex loopless symmetric digraph $D$ with $\delta^0(D) \ge \lfloor(n+k-1)/2\rfloor$ admitting no $k$-strong orientation.
3. **Exact Sharp Dichotomy (`KStrongThresholdCert.exact_sharp_threshold_dichotomy`):**
   Combines both directions for $n \ge 10^9$, $k \ge 1$, and $k + 1 \le n$ at the exact wall $n = 3k + 1$.

### Scope Note

- **Formal proof-kernel scope (Layer 1):** Theorems 1 and 2 are formally proved in pure zero-Mathlib Lean 4.36.0 uniformly for all $n \ge n_0 = 10^9$ (using a pure-integer regime split at $100(n - 3k) \ge n$ versus $100(n - 3k) < n$ with exact finite counting over $\mathrm{Fin}\,M \to \mathrm{Fin}\,8$ and Event-$H$ conditioning in Regime 2 with $\Pr(H) \ge n^{-6}$). All 247 named theorems and 95 definitions/inductives are checked by three independent Lean proof kernels across four runs with **zero Mathlib dependencies**, **zero `sorry`/`sorryAx`**, **zero `admit`**, **zero `native_decide`**, **zero `Float`**, **zero library metaprogramming/syntax/instance/attribute/`set_option`/guillemet/raw-string directives**, and **no axioms outside `{propext, Classical.choice, Quot.sound}`**.
- **Separate computational verifier scope (Layer 2):** The standalone zero-float C++17 and Python computational verifiers independently cross-check concrete numerical inequalities, finite tables, and finite-order benchmark instances against archived receipts; they are executable benchmarks rather than proof-kernel checks of the universal quantified theorems.
- **Tamper audit and deterministic PDF scope (Layers 3–4):** The tamper suite runs 140 diagnostic-matched controls and deterministic manuscript reproducibility checks (`Tectonic 0.17.0` 2/2 bit-exact builds); full end-to-end cryptographic integrity of the release tree is enforced by anchored `EXPECTED_MANIFEST_SHA256`.

## Verification Architecture

| Layer | Component | Independent Checks |
| :--- | :--- | :--- |
| **Layer 0** | `MANIFEST.sha256` & inventory gate | Exact file/dir inventory (ignores real top-level `.git/` directory, rejects `.git` symlinks, explicitly forbids `__pycache__` and `*.pyc`/`*.pyo`), `O_NONBLOCK\|O_NOFOLLOW` SHA-256, safe umask modes, optional `EXPECTED_MANIFEST_SHA256` anchor |
| **Layer 1** | `lean/verify_lean.sh` | **Three independent proof kernels across four runs** (`lake --wfail build`, `leanchecker --fresh`, `nanoda_bin` 4,198 decls, `con-ron --verified` 3,908 decls; exact diff `290 = 153 ctors + 133 recs + 4 quots`), compiled-environment complete-library bijection (`DumpEnvInventory.lean` across the umbrella module `KStrongThresholdCert` and all 12 submodules, auditing all 1,467 compiled constants and verifying exact name + kind bijection for **247/247 theorems and 95/95 definitions/inductives** via 45 exported roots), strict LF/control-char axiom audit, recursive state-machine Lean lexer with strict module import allowlist and library bans (metaprogramming/meta/eval/instance/attribute/`set_option`/guillemets/raw strings/`sorryAx`), exact pinned kernel totals (`4,198`/`3,908`/diff `290`), top-level `_root_`-qualified `CheckStatements.lean` pinning library definitions, recursors, core `Nat` instances, concrete numerals (`1`, `2`, `3`, `10^9`) via `with_reducible rfl`, and headline theorem signatures against accidental or library-side drift, plus live `PrintConstants.lean` export |
| **Layer 2** | `verifiers/verify_kstrong_cpp.cpp` & `verifiers/verify_kstrong_python.py` | Separate standalone zero-float computational verifiers (C++17 `-O3` + ASan/UBSan and Python stdlib `-O -B` + `-B`) requiring non-empty `--constants` in certification mode (raw-byte strict ASCII parser rejecting non-ASCII/control bytes such as NBSP/U+2028/vertical tab, ASCII space/tab trim and ASCII decimal digits only; explicit `--self-test` tagged `mode=self_test`), cross-checking all 9 live Lean constants, 19 exact arbitrary-precision inequalities (including `32*7^8 <= 11*8^8` margin `75,744`, signed single-coordinate MGF tables across both 4/4 and 2/3/3 distributions and both sign choices, and all 7 Lean `poly_n_lt_two_pow_div` calls), Fin-8 / 64 parity-triple tables, 42 finite-order sharpness pairs (8 parameter pairs at 4 vertex orders `n = 2, 3, 4, 5` / 2,158 orientations), 5 Hakimi benchmarks (independently recomputing every vertex out-degree directly from the final orientation matrix and checking zero self-loops and exact single-direction edge orientation), and 8 concrete wall $k$-strong BFS checks against archived receipts |
| **Layer 3** | `audit/tamper_suite.py` | 140 diagnostic-matched controls (15 positive, 125 negative; canonical `roster_sha256` `70c3fe771644e164b19715fc0a68ed3c4c950bd7eac19cc68e6266f7963c1ab7` hard-coded, independently recomputed, and mode-checked for `python_optimized=True` vs `False` in `verify_all.sh`) run under both `python3 -O -B` and `python3 -B`, covering C++17/Python constant/whitespace/`RECEIPT_MISMATCH` self-test/suppressed-Hakimi-matrix controls, strict axiom-parser controls, compiled-env bijection controls (unused umbrella theorem and kind mismatch), recursive Lean lexer controls (`macro_rules`, line-comment-hidden `instance`, `import Lean`/`run_meta`, guillemets, `set_option`/`sorryAx`, raw strings, nested strings inside `s!"{...}"`), `CheckStatements.lean` controls (definitions, recursors, `LE Nat`, local namespace shadowing, numeral-specific `OfNat Nat 3` override), exact pinned kernel-count controls, manifest/dummy-roster/duplicated-mode controls, zero-exemption bundle text/path hygiene (NFKC + NFD normalization, stripping all Unicode `Cf`/`Mn`/`Mc`/`Me` categories, mapping common Cyrillic/Greek Latin-confusables, and matching multi-character separator runs `[-_ \t./\\|~·•\u2010-\u2015]+`), and pure-stdlib PDF `/ObjStm` + `/ToUnicode` CMap extraction (`#XX` name unescaping and comment stripping before structural dictionary matching, two-pass indirect `/Length`/`/Filter`/`/DecodeParms` resolution, complete `FlateDecode`/`ASCIIHexDecode`/`ASCII85Decode` stream decoding, UTF-16BE metadata, percent-decoded `/URI`, `/Outlines`, `/ActualText`, PDF comments, positive prose anchors, 2-byte CID controls, and explicit rejection of unsupported filters, `/Encrypt`, external `/F` streams, `/Predictor > 1`, empty/malformed `/ObjStm`, duplicate object numbers, leftover compressed bytes, and trailing post-`%%EOF` payloads; full cryptographic file integrity is anchored by `MANIFEST.sha256`) |
| **Layer 4** | `paper/kstrong_orientation_threshold_cert.tex` | 2/2 bit-exact deterministic Tectonic 0.17.0 PDF build (`TZ=UTC SOURCE_DATE_EPOCH=1798329600`), both `--keep-logs` engine logs inspected with broad warning detector, 0 warnings, 0 hyperref issues, 0 overfull/underfull boxes |

## Prerequisites and Verified Tool Versions

| Tool | Required Version / Role |
| :--- | :--- |
| Lean 4 & Lake | `leanprover/lean4:v4.36.0` (`lean`, `lake`, `leanchecker`, `leanexport`) |
| Independent Rust Kernels | `nanoda_bin` and `con-ron` (co-installed in the Lean 4.36.0 toolchain bin directory) |
| C++17 Compiler | `clang++` or `g++` with C++17 and `-fsanitize=address,undefined` support |
| Python 3 | Python 3.10+ standard library only (zero third-party packages) |
| Tectonic | `Tectonic 0.17.0` (tested on macOS arm64 with default TeX Live support bundle; deterministic `-X compile --reruns 2 --keep-logs` with `TZ=UTC SOURCE_DATE_EPOCH=1798329600`) |

## Quick Start (Read-Only Clean-Room Replay)

```bash
./verify_all.sh
```

To anchor verification against a published manifest digest:

```bash
EXPECTED_MANIFEST_SHA256="<64-hex-sha256-of-MANIFEST.sha256>" ./verify_all.sh
```

## Directory Layout

- `lean/` — Pure Zero-Mathlib Lean 4.36.0 formalization (17 files, 10,599 lines, 247 theorems/lemmas, 95 definitions/structures) and `verify_lean.sh`
- `verifiers/` — Dual independent zero-float C++17 and Python computational verifiers, plus strict axiom and compiled-environment NDJSON bijection checkers
- `receipts/verifiers/` — Canonical deterministic certification JSON verifier receipts
- `audit/tamper_suite.py` — 140-control adversarial tamper, statement-fidelity, manifest security, and deep text/PDF `ToUnicode` CMap hygiene suite
- `paper/` — Publication LaTeX source and deterministically compiled PDF manuscript
- `verify_all.sh` — Complete read-only end-to-end verification pipeline
- `MANIFEST.sha256` — Frozen SHA-256 inventory of all release files

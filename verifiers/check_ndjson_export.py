#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Shared complete recursive structural validator for Lean 4 NDJSON exports.

Invoked by `lean/verify_lean.sh` and `audit/tamper_suite.py` (single source of truth).
Runs under `python3 -O -B` with zero AST `assert` statements, zero broad `except`
clauses, and zero floats.

Enforces across EVERY supported lean4export 3.1.0 record variant:
  - Distinct requested target theorem and definition names.
  - Strict binary NDJSON line framing (LF/CRLF terminated, no bare CR, no blank
    lines, no non-RFC-8259 whitespace).
  - Strict JSON decoding (rejects duplicate keys, floats, NaN/Inf).
  - Exactly one initial `meta` header record on record 1 with format version "3.1.0".
  - Exact permitted top-level and nested keysets for EVERY supported record variant.
  - Genuine Lean 4.36.0 `mdata.data` schema and strict enum/UInt32/ASCII-digit bounds.
  - Global uniqueness of name, level, expression IDs, and declared constant names.
  - Full reference resolution for all declaration-bearing references.
  - Compiled-environment complete-library bijection (`--env-inventory`): verifies
    exact name AND kind (`thm` / `def` / `inductive` / `ctor` / `rec`) agreement
    against the compiled Lean environment across the umbrella module
    `KStrongThresholdCert` and all 12 submodules, with strict 3-axiom allowlist
    (`propext`, `Classical.choice`, `Quot.sound`).
"""

import json
import pathlib
import sys


ALLOWED_AXIOMS = {
    (("str", "propext"),),
    (("str", "Classical"), ("str", "choice")),
    (("str", "Quot"), ("str", "sound")),
}
ALLOWED_AXIOM_STRS = frozenset({"propext", "Classical.choice", "Quot.sound"})

ALLOWED_RECORD_KEYSETS = {
    ("meta",),
    ("in", "str"),
    ("in", "num"),
    ("il", "succ"),
    ("il", "max"),
    ("il", "imax"),
    ("il", "param"),
    ("ie", "sort"),
    ("bvar", "ie"),
    ("const", "ie"),
    ("app", "ie"),
    ("ie", "lam"),
    ("forallE", "ie"),
    ("ie", "letE"),
    ("ie", "proj"),
    ("ie", "natVal"),
    ("ie", "strVal"),
    ("ie", "mdata"),
    ("thm",),
    ("def",),
    ("axiom",),
    ("inductive",),
    ("quot",),
    ("opaque",),
}

ALLOWED_BINDER_INFOS = {"default", "implicit", "strictImplicit", "instImplicit"}
ALLOWED_DEF_SAFETIES = {"safe", "unsafe", "partial"}
ALLOWED_QUOT_KINDS = {"type", "ctor", "lift", "ind"}
UINT32_MAX = 4294967295
RFC8259_LINE_WS = frozenset(" \t")


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def is_strict_int(x):
    return type(x) is int


def req_nonneg_int(x, label, lineno):
    require(is_strict_int(x) and x >= 0, f"Bad non-negative strict int {label}={x!r} at line {lineno}")
    return x


def req_uint32(x, label, lineno):
    require(
        is_strict_int(x) and 0 <= x <= UINT32_MAX,
        f"Bad UInt32 {label}={x!r} (must satisfy 0 <= x <= {UINT32_MAX}) at line {lineno}",
    )
    return x


def req_bool(x, label, lineno):
    require(type(x) is bool, f"Bad bool {label}={x!r} at line {lineno}")
    return x


def req_str(x, label, lineno):
    require(type(x) is str, f"Bad str {label}={x!r} at line {lineno}")
    return x


def req_ascii_nonempty_str(x, label, lineno):
    s = req_str(x, label, lineno)
    require(len(s) > 0 and s.isascii(), f"Bad non-empty ASCII str {label}={x!r} at line {lineno}")
    return s


def req_ascii_digits(x, label, lineno):
    s = req_str(x, label, lineno)
    require(len(s) > 0 and s.isascii() and s.isdigit(),
            f"Bad ASCII decimal digits {label}={x!r} at line {lineno}")
    return s


def req_exact_keys(rec, expected_keys, label, lineno):
    require(isinstance(rec, dict), f"Non-dict {label} at line {lineno}")
    actual = set(rec.keys())
    if actual != expected_keys:
        missing = sorted(expected_keys - actual)
        extra = sorted(actual - expected_keys)
        raise RuntimeError(
            f"Schema keyset mismatch for {label} at line {lineno}: missing={missing}, extra={extra}"
        )


def req_name_ref(x, names, label, lineno):
    require(is_strict_int(x) and x in names, f"Bad or nonexistent name ref {label}={x!r} at line {lineno}")
    return x


def req_level_ref(x, levels, label, lineno):
    require(is_strict_int(x) and x in levels, f"Bad or nonexistent level ref {label}={x!r} at line {lineno}")
    return x


def req_expr_ref(x, exprs, label, lineno):
    require(is_strict_int(x) and x in exprs, f"Bad or nonexistent expr ref {label}={x!r} at line {lineno}")
    return x


def req_name_list(vals, names, label, lineno):
    require(isinstance(vals, list), f"Non-list {label} at line {lineno}")
    out = []
    for idx, v in enumerate(vals):
        out.append(req_name_ref(v, names, f"{label}[{idx}]", lineno))
    return out


def req_level_list(vals, levels, label, lineno):
    require(isinstance(vals, list), f"Non-list {label} at line {lineno}")
    for idx, v in enumerate(vals):
        req_level_ref(v, levels, f"{label}[{idx}]", lineno)


def validate_meta_record(meta_rec, lineno):
    req_exact_keys(meta_rec, {"exporter", "format", "lean"}, "meta", lineno)
    exp = meta_rec["exporter"]
    req_exact_keys(exp, {"name", "version"}, "meta.exporter", lineno)
    req_ascii_nonempty_str(exp["name"], "meta.exporter.name", lineno)
    req_ascii_nonempty_str(exp["version"], "meta.exporter.version", lineno)
    fmt = meta_rec["format"]
    req_exact_keys(fmt, {"version"}, "meta.format", lineno)
    fmt_ver = req_ascii_nonempty_str(fmt["version"], "meta.format.version", lineno)
    require(fmt_ver == "3.1.0", f"Unsupported meta.format.version={fmt_ver!r} at line {lineno}")
    ln_info = meta_rec["lean"]
    req_exact_keys(ln_info, {"githash", "version"}, "meta.lean", lineno)
    req_ascii_nonempty_str(ln_info["githash"], "meta.lean.githash", lineno)
    req_ascii_nonempty_str(ln_info["version"], "meta.lean.version", lineno)


def validate_def_hints(hints, lineno):
    if type(hints) is str:
        require(hints in ("opaque", "abbrev"),
                f"Invalid def.hints string {hints!r} at line {lineno}")
    elif isinstance(hints, dict):
        req_exact_keys(hints, {"regular"}, "def.hints", lineno)
        req_uint32(hints["regular"], "def.hints.regular", lineno)
    else:
        raise RuntimeError(f"Invalid def.hints value {hints!r} at line {lineno}")


def validate_mdata_payload(rec, exprs, lineno):
    req_exact_keys(rec, {"data", "expr"}, "mdata", lineno)
    req_expr_ref(rec["expr"], exprs, "mdata.expr", lineno)
    data = rec["data"]
    require(isinstance(data, dict), f"Non-object mdata.data at line {lineno}: {type(data).__name__}")
    for k, v in data.items():
        require(type(k) is str and len(k) > 0, f"Invalid mdata.data key {k!r} at line {lineno}")
        require(type(v) is str, f"Non-string mdata.data[{k!r}] value {v!r} at line {lineno}")


def reject_duplicate_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise RuntimeError(f"Duplicate JSON key in record: {k!r}")
        out[k] = v
    return out


def reject_float(tok):
    raise RuntimeError(f"Unexpected floating-point literal in JSON record: {tok!r}")


def reject_constant(tok):
    raise RuntimeError(f"Unexpected non-finite JSON constant in record: {tok!r}")


def decode_ndjson_record_bytes(rec_bytes, lineno):
    if rec_bytes.endswith(b"\r"):
        rec_bytes = rec_bytes[:-1]
    require(b"\r" not in rec_bytes, f"Bare CR character rejected in NDJSON record at line {lineno}")
    line = rec_bytes.decode("utf-8")
    require(len(line) > 0, f"Blank NDJSON record rejected at line {lineno}")
    i = 0
    n = len(line)
    while i < n and line[i] in RFC8259_LINE_WS:
        i += 1
    require(i < n, f"Blank whitespace-only NDJSON record rejected at line {lineno}")
    j = n - 1
    while j >= i and line[j] in RFC8259_LINE_WS:
        j -= 1
    require(
        line[i] == "{" and line[j] == "}",
        f"Invalid non-RFC-8259 whitespace or non-object framing in NDJSON record at line {lineno}",
    )
    return line


def _parse_tagged_name_json(raw_name, label):
    require(isinstance(raw_name, list) and len(raw_name) > 0, f"Bad tagged name in {label}: {raw_name!r}")
    segs = []
    for idx, seg in enumerate(raw_name):
        require(isinstance(seg, list) and len(seg) == 2, f"Bad name segment {idx} in {label}: {seg!r}")
        tag, val = seg[0], seg[1]
        if tag == "str":
            require(type(val) is str and len(val) > 0, f"Bad str segment in {label}: {val!r}")
            require("." not in val, f"Dotted name segment rejected in {label}: {val!r}")
            require("\u00ab" not in val and "\u00bb" not in val, f"Guillemet name segment rejected in {label}: {val!r}")
            segs.append(("str", val))
        elif tag == "num":
            require(is_strict_int(val) and val >= 0, f"Bad num segment in {label}: {val!r}")
            segs.append(("num", val))
        else:
            raise RuntimeError(f"Unknown name segment tag {tag!r} in {label}")
    return tuple(segs)


def load_env_inventory(inv_path):
    """Load and validate compiled Lean environment inventory emitted by DumpEnvInventory.lean."""
    raw = pathlib.Path(inv_path).read_text(encoding="utf-8")
    obj = json.loads(
        raw,
        object_pairs_hook=reject_duplicate_keys,
        parse_float=reject_float,
        parse_constant=reject_constant,
    )
    req_exact_keys(
        obj,
        {"all_const_count", "all_module_decls", "library_modules", "user_decls"},
        "env_inventory",
        1,
    )
    lib_mods = obj["library_modules"]
    require(isinstance(lib_mods, list) and len(lib_mods) >= 1, "env_inventory.library_modules must be non-empty list")
    mod_set = set()
    for m in lib_mods:
        require(type(m) is str and (m == "KStrongThresholdCert" or m.startswith("KStrongThresholdCert.")),
                f"Invalid module in env_inventory.library_modules: {m!r}")
        require(m not in mod_set, f"Duplicate module in env_inventory.library_modules: {m!r}")
        mod_set.add(m)
    require("KStrongThresholdCert" in mod_set, "Umbrella module KStrongThresholdCert missing from env_inventory")

    all_count = req_nonneg_int(obj["all_const_count"], "env_inventory.all_const_count", 1)
    all_raw = obj["all_module_decls"]
    require(isinstance(all_raw, list) and len(all_raw) == all_count,
            f"env_inventory.all_module_decls count mismatch: {len(all_raw) if isinstance(all_raw, list) else -1} != {all_count}")
    all_decls = {}
    for idx, rec in enumerate(all_raw):
        req_exact_keys(rec, {"kind", "module", "name"}, f"env_inventory.all_module_decls[{idx}]", 1)
        kind = req_str(rec["kind"], f"all_module_decls[{idx}].kind", 1)
        require(kind in {"thm", "def", "inductive", "ctor", "rec"},
                f"Forbidden compiled-env declaration kind {kind!r} at all_module_decls[{idx}]")
        mod = req_str(rec["module"], f"all_module_decls[{idx}].module", 1)
        require(mod in mod_set, f"Unknown module {mod!r} in all_module_decls[{idx}]")
        ntup = _parse_tagged_name_json(rec["name"], f"all_module_decls[{idx}]")
        require(ntup not in all_decls, f"Duplicate compiled-env decl {ntup!r}")
        all_decls[ntup] = (kind, mod)

    user_raw = obj["user_decls"]
    require(isinstance(user_raw, list), "env_inventory.user_decls must be list")
    user_decls = {}
    for idx, rec in enumerate(user_raw):
        req_exact_keys(rec, {"axioms", "kind", "module", "name"}, f"env_inventory.user_decls[{idx}]", 1)
        kind = req_str(rec["kind"], f"user_decls[{idx}].kind", 1)
        require(kind in {"thm", "def", "inductive"},
                f"Unexpected user_decl kind {kind!r} at user_decls[{idx}]")
        mod = req_str(rec["module"], f"user_decls[{idx}].module", 1)
        require(mod in mod_set, f"Unknown module {mod!r} in user_decls[{idx}]")
        ntup = _parse_tagged_name_json(rec["name"], f"user_decls[{idx}]")
        require(ntup not in user_decls, f"Duplicate user_decl {ntup!r}")
        require(ntup in all_decls and all_decls[ntup] == (kind, mod),
                f"user_decl {ntup!r} inconsistent with all_module_decls")
        axs = rec["axioms"]
        require(isinstance(axs, list), f"Bad axioms list for user_decl {ntup!r}")
        for ax in axs:
            require(type(ax) is str and ax in ALLOWED_AXIOM_STRS,
                    f"Unpermitted axiom {ax!r} reported in env_inventory for {ntup!r}")
        user_decls[ntup] = (kind, mod)

    return user_decls, all_decls, mod_set


def _is_library_constant_tuple(ntup):
    if len(ntup) >= 1 and ntup[0] == ("str", "KStrongThresholdCert"):
        return True
    if len(ntup) >= 2 and ntup[0] == ("str", "_private") and ntup[1] == ("str", "KStrongThresholdCert"):
        return True
    return False


def validate_ndjson_export(ndjson_path, targets, def_targets=None, env_inventory_path=None):
    def_targets = list(def_targets or [])
    require(len(targets) > 0, "No target theorem names provided")
    target_tuples = []
    seen_targets = set()
    for t in targets:
        require(type(t) is str and len(t) > 0, f"Invalid target theorem name: {t!r}")
        tt = tuple(("str", seg) for seg in t.split("."))
        require(tt not in seen_targets, f"Duplicate requested target theorem: {t!r}")
        seen_targets.add(tt)
        target_tuples.append(tt)

    def_target_tuples = []
    seen_def_targets = set()
    for dt in def_targets:
        require(type(dt) is str and len(dt) > 0, f"Invalid def target name: {dt!r}")
        dtt = tuple(("str", seg) for seg in dt.split("."))
        require(dtt not in seen_def_targets, f"Duplicate requested def target: {dt!r}")
        require(dtt not in seen_targets, f"Target appears in both theorem and def targets: {dt!r}")
        seen_def_targets.add(dtt)
        def_target_tuples.append(dtt)

    names = {0: ()}
    levels = {0}
    exprs = set()
    declared_names = set()
    ndjson_decl_kinds = {}
    decl_refs_to_resolve = []
    found_thms = set()
    found_defs = set()
    found_inductives = set()
    found_axioms = set()
    ctor_count = 0
    rec_count = 0
    quot_count = 0
    record_idx = 0
    saw_meta = False

    def register_decl(nid, kind, lineno):
        nm = names[nid]
        require(nm not in declared_names, f"Duplicate declaration name {nm!r} ({kind}) at line {lineno}")
        declared_names.add(nm)
        ndjson_decl_kinds[nm] = kind
        return nm

    with pathlib.Path(ndjson_path).open("rb") as fh:
        raw_bytes = fh.read()
        require(len(raw_bytes) > 0, "Empty NDJSON export")
        require(raw_bytes.endswith(b"\n"), "NDJSON export must terminate every record with LF")
        for lineno, rec_bytes in enumerate(raw_bytes[:-1].split(b"\n"), 1):
            line = decode_ndjson_record_bytes(rec_bytes, lineno)
            record_idx += 1
            obj = json.loads(
                line,
                object_pairs_hook=reject_duplicate_keys,
                parse_float=reject_float,
                parse_constant=reject_constant,
            )
            require(isinstance(obj, dict), f"Non-object JSON at line {lineno}")
            ks = tuple(sorted(obj.keys()))
            require(
                ks in ALLOWED_RECORD_KEYSETS,
                f"Ambiguous or unsupported NDJSON record keys {ks} at line {lineno}",
            )

            if record_idx == 1:
                require(ks == ("meta",), f"Missing initial meta header record at line {lineno} (got {ks})")
                validate_meta_record(obj["meta"], lineno)
                saw_meta = True
                continue
            if ks == ("meta",):
                raise RuntimeError(f"Duplicate meta header record at line {lineno}")

            if ks == ("in", "str"):
                nid = obj["in"]
                require(is_strict_int(nid) and nid > 0, f"Bad name id {nid!r} at line {lineno}")
                require(nid not in names, f"Duplicate name id {nid} at line {lineno}")
                rec = obj["str"]
                req_exact_keys(rec, {"pre", "str"}, "in.str", lineno)
                pre = req_name_ref(rec["pre"], names, "str.pre", lineno)
                seg = req_str(rec["str"], "str.str", lineno)
                require("." not in seg, f"Dotted str component spoof rejected: {seg!r} at line {lineno}")
                names[nid] = names[pre] + (("str", seg),)

            elif ks == ("in", "num"):
                nid = obj["in"]
                require(is_strict_int(nid) and nid > 0, f"Bad name id {nid!r} at line {lineno}")
                require(nid not in names, f"Duplicate name id {nid} at line {lineno}")
                rec = obj["num"]
                req_exact_keys(rec, {"pre", "i"}, "in.num", lineno)
                pre = req_name_ref(rec["pre"], names, "num.pre", lineno)
                num = req_nonneg_int(rec["i"], "num.i", lineno)
                names[nid] = names[pre] + (("num", num),)

            elif ks == ("il", "succ"):
                lid = obj["il"]
                require(is_strict_int(lid) and lid > 0, f"Bad level id {lid!r} at line {lineno}")
                require(lid not in levels, f"Duplicate level id {lid} at line {lineno}")
                req_level_ref(obj["succ"], levels, "il.succ", lineno)
                levels.add(lid)

            elif ks in (("il", "max"), ("il", "imax")):
                tag = "max" if ks == ("il", "max") else "imax"
                lid = obj["il"]
                require(is_strict_int(lid) and lid > 0, f"Bad level id {lid!r} at line {lineno}")
                require(lid not in levels, f"Duplicate level id {lid} at line {lineno}")
                pair = obj[tag]
                require(isinstance(pair, list) and len(pair) == 2, f"Bad il.{tag} pair at line {lineno}")
                req_level_ref(pair[0], levels, f"il.{tag}[0]", lineno)
                req_level_ref(pair[1], levels, f"il.{tag}[1]", lineno)
                levels.add(lid)

            elif ks == ("il", "param"):
                lid = obj["il"]
                require(is_strict_int(lid) and lid > 0, f"Bad level id {lid!r} at line {lineno}")
                require(lid not in levels, f"Duplicate level id {lid} at line {lineno}")
                req_name_ref(obj["param"], names, "il.param", lineno)
                levels.add(lid)

            elif ks == ("ie", "sort"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_level_ref(obj["sort"], levels, "ie.sort", lineno)
                exprs.add(eid)

            elif ks == ("bvar", "ie"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_nonneg_int(obj["bvar"], "ie.bvar", lineno)
                exprs.add(eid)

            elif ks == ("const", "ie"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["const"]
                req_exact_keys(rec, {"name", "us"}, "const", lineno)
                cid = req_name_ref(rec["name"], names, "const.name", lineno)
                req_level_list(rec["us"], levels, "const.us", lineno)
                decl_refs_to_resolve.append((names[cid], "const.name", lineno))
                exprs.add(eid)

            elif ks == ("app", "ie"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["app"]
                req_exact_keys(rec, {"fn", "arg"}, "app", lineno)
                req_expr_ref(rec["fn"], exprs, "app.fn", lineno)
                req_expr_ref(rec["arg"], exprs, "app.arg", lineno)
                exprs.add(eid)

            elif ks in (("ie", "lam"), ("forallE", "ie")):
                tag = "lam" if ks == ("ie", "lam") else "forallE"
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj[tag]
                req_exact_keys(rec, {"name", "type", "body", "binderInfo"}, tag, lineno)
                req_name_ref(rec["name"], names, f"{tag}.name", lineno)
                req_expr_ref(rec["type"], exprs, f"{tag}.type", lineno)
                req_expr_ref(rec["body"], exprs, f"{tag}.body", lineno)
                bi = req_str(rec["binderInfo"], f"{tag}.binderInfo", lineno)
                require(bi in ALLOWED_BINDER_INFOS,
                        f"Invalid {tag}.binderInfo={bi!r} at line {lineno}")
                exprs.add(eid)

            elif ks == ("ie", "letE"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["letE"]
                req_exact_keys(rec, {"name", "type", "value", "body", "nondep"}, "letE", lineno)
                req_name_ref(rec["name"], names, "letE.name", lineno)
                req_expr_ref(rec["type"], exprs, "letE.type", lineno)
                req_expr_ref(rec["value"], exprs, "letE.value", lineno)
                req_expr_ref(rec["body"], exprs, "letE.body", lineno)
                req_bool(rec["nondep"], "letE.nondep", lineno)
                exprs.add(eid)

            elif ks == ("ie", "proj"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["proj"]
                req_exact_keys(rec, {"typeName", "idx", "struct"}, "proj", lineno)
                tid = req_name_ref(rec["typeName"], names, "proj.typeName", lineno)
                req_nonneg_int(rec["idx"], "proj.idx", lineno)
                req_expr_ref(rec["struct"], exprs, "proj.struct", lineno)
                decl_refs_to_resolve.append((names[tid], "proj.typeName", lineno))
                exprs.add(eid)

            elif ks == ("ie", "natVal"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_ascii_digits(obj["natVal"], "ie.natVal", lineno)
                exprs.add(eid)

            elif ks == ("ie", "strVal"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_str(obj["strVal"], "ie.strVal", lineno)
                exprs.add(eid)

            elif ks == ("ie", "mdata"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                validate_mdata_payload(obj["mdata"], exprs, lineno)
                exprs.add(eid)

            elif ks == ("thm",):
                rec = obj["thm"]
                req_exact_keys(rec, {"all", "levelParams", "name", "type", "value"}, "thm", lineno)
                nid = req_name_ref(rec["name"], names, "thm.name", lineno)
                req_expr_ref(rec["type"], exprs, "thm.type", lineno)
                req_expr_ref(rec["value"], exprs, "thm.value", lineno)
                req_name_list(rec["levelParams"], names, "thm.levelParams", lineno)
                all_ids = req_name_list(rec["all"], names, "thm.all", lineno)
                require(nid in all_ids, f"thm.name not present in thm.all at line {lineno}")
                for aid in all_ids:
                    decl_refs_to_resolve.append((names[aid], "thm.all", lineno))
                nm = register_decl(nid, "thm", lineno)
                found_thms.add(nm)

            elif ks == ("axiom",):
                rec = obj["axiom"]
                req_exact_keys(rec, {"isUnsafe", "levelParams", "name", "type"}, "axiom", lineno)
                nid = req_name_ref(rec["name"], names, "axiom.name", lineno)
                req_expr_ref(rec["type"], exprs, "axiom.type", lineno)
                req_name_list(rec["levelParams"], names, "axiom.levelParams", lineno)
                req_bool(rec["isUnsafe"], "axiom.isUnsafe", lineno)
                nm = register_decl(nid, "axiom", lineno)
                found_axioms.add(nm)

            elif ks == ("def",):
                rec = obj["def"]
                req_exact_keys(rec, {"all", "hints", "levelParams", "name", "safety", "type", "value"}, "def", lineno)
                nid = req_name_ref(rec["name"], names, "def.name", lineno)
                req_expr_ref(rec["type"], exprs, "def.type", lineno)
                req_expr_ref(rec["value"], exprs, "def.value", lineno)
                req_name_list(rec["levelParams"], names, "def.levelParams", lineno)
                all_ids = req_name_list(rec["all"], names, "def.all", lineno)
                require(nid in all_ids, f"def.name not present in def.all at line {lineno}")
                for aid in all_ids:
                    decl_refs_to_resolve.append((names[aid], "def.all", lineno))
                safety = req_str(rec["safety"], "def.safety", lineno)
                require(safety in ALLOWED_DEF_SAFETIES,
                        f"Invalid def.safety={safety!r} at line {lineno}")
                validate_def_hints(rec["hints"], lineno)
                nm = register_decl(nid, "def", lineno)
                found_defs.add(nm)

            elif ks == ("opaque",):
                rec = obj["opaque"]
                req_exact_keys(rec, {"all", "isUnsafe", "levelParams", "name", "type", "value"}, "opaque", lineno)
                nid = req_name_ref(rec["name"], names, "opaque.name", lineno)
                req_expr_ref(rec["type"], exprs, "opaque.type", lineno)
                req_expr_ref(rec["value"], exprs, "opaque.value", lineno)
                req_name_list(rec["levelParams"], names, "opaque.levelParams", lineno)
                all_ids = req_name_list(rec["all"], names, "opaque.all", lineno)
                require(nid in all_ids, f"opaque.name not present in opaque.all at line {lineno}")
                for aid in all_ids:
                    decl_refs_to_resolve.append((names[aid], "opaque.all", lineno))
                req_bool(rec["isUnsafe"], "opaque.isUnsafe", lineno)
                register_decl(nid, "opaque", lineno)

            elif ks == ("quot",):
                rec = obj["quot"]
                req_exact_keys(rec, {"kind", "levelParams", "name", "type"}, "quot", lineno)
                nid = req_name_ref(rec["name"], names, "quot.name", lineno)
                req_expr_ref(rec["type"], exprs, "quot.type", lineno)
                req_name_list(rec["levelParams"], names, "quot.levelParams", lineno)
                qk = req_str(rec["kind"], "quot.kind", lineno)
                require(qk in ALLOWED_QUOT_KINDS, f"Invalid quot.kind={qk!r} at line {lineno}")
                register_decl(nid, "quot", lineno)
                quot_count += 1

            elif ks == ("inductive",):
                rec = obj["inductive"]
                req_exact_keys(rec, {"types", "ctors", "recs"}, "inductive", lineno)
                types_list = rec["types"]
                ctors_list = rec["ctors"]
                recs_list = rec["recs"]
                require(isinstance(types_list, list) and isinstance(ctors_list, list) and isinstance(recs_list, list),
                        f"Bad inductive lists at line {lineno}")
                for t_idx, it in enumerate(types_list):
                    req_exact_keys(
                        it,
                        {"all", "ctors", "isRec", "isReflexive", "isUnsafe", "levelParams",
                         "name", "numIndices", "numNested", "numParams", "type"},
                        f"inductive.types[{t_idx}]", lineno,
                    )
                    nid = req_name_ref(it["name"], names, f"inductive.types[{t_idx}].name", lineno)
                    req_expr_ref(it["type"], exprs, f"inductive.types[{t_idx}].type", lineno)
                    req_name_list(it["levelParams"], names, f"inductive.types[{t_idx}].levelParams", lineno)
                    for aid in req_name_list(it["all"], names, f"inductive.types[{t_idx}].all", lineno):
                        decl_refs_to_resolve.append((names[aid], f"inductive.types[{t_idx}].all", lineno))
                    for cid in req_name_list(it["ctors"], names, f"inductive.types[{t_idx}].ctors", lineno):
                        decl_refs_to_resolve.append((names[cid], f"inductive.types[{t_idx}].ctors", lineno))
                    req_nonneg_int(it["numParams"], f"inductive.types[{t_idx}].numParams", lineno)
                    req_nonneg_int(it["numIndices"], f"inductive.types[{t_idx}].numIndices", lineno)
                    req_nonneg_int(it["numNested"], f"inductive.types[{t_idx}].numNested", lineno)
                    req_bool(it["isRec"], f"inductive.types[{t_idx}].isRec", lineno)
                    req_bool(it["isReflexive"], f"inductive.types[{t_idx}].isReflexive", lineno)
                    req_bool(it["isUnsafe"], f"inductive.types[{t_idx}].isUnsafe", lineno)
                    nm = register_decl(nid, "inductive", lineno)
                    found_inductives.add(nm)
                for c_idx, ct in enumerate(ctors_list):
                    req_exact_keys(
                        ct,
                        {"cidx", "induct", "isUnsafe", "levelParams", "name",
                         "numFields", "numParams", "type"},
                        f"inductive.ctors[{c_idx}]", lineno,
                    )
                    nid = req_name_ref(ct["name"], names, f"inductive.ctors[{c_idx}].name", lineno)
                    ind_id = req_name_ref(ct["induct"], names, f"inductive.ctors[{c_idx}].induct", lineno)
                    decl_refs_to_resolve.append((names[ind_id], f"inductive.ctors[{c_idx}].induct", lineno))
                    req_expr_ref(ct["type"], exprs, f"inductive.ctors[{c_idx}].type", lineno)
                    req_name_list(ct["levelParams"], names, f"inductive.ctors[{c_idx}].levelParams", lineno)
                    req_nonneg_int(ct["cidx"], f"inductive.ctors[{c_idx}].cidx", lineno)
                    req_nonneg_int(ct["numParams"], f"inductive.ctors[{c_idx}].numParams", lineno)
                    req_nonneg_int(ct["numFields"], f"inductive.ctors[{c_idx}].numFields", lineno)
                    req_bool(ct["isUnsafe"], f"inductive.ctors[{c_idx}].isUnsafe", lineno)
                    register_decl(nid, "ctor", lineno)
                    ctor_count += 1
                for r_idx, rr in enumerate(recs_list):
                    req_exact_keys(
                        rr,
                        {"all", "isUnsafe", "k", "levelParams", "name", "numIndices",
                         "numMinors", "numMotives", "numParams", "rules", "type"},
                        f"inductive.recs[{r_idx}]", lineno,
                    )
                    nid = req_name_ref(rr["name"], names, f"inductive.recs[{r_idx}].name", lineno)
                    req_expr_ref(rr["type"], exprs, f"inductive.recs[{r_idx}].type", lineno)
                    req_name_list(rr["levelParams"], names, f"inductive.recs[{r_idx}].levelParams", lineno)
                    for aid in req_name_list(rr["all"], names, f"inductive.recs[{r_idx}].all", lineno):
                        decl_refs_to_resolve.append((names[aid], f"inductive.recs[{r_idx}].all", lineno))
                    req_nonneg_int(rr["numParams"], f"inductive.recs[{r_idx}].numParams", lineno)
                    req_nonneg_int(rr["numIndices"], f"inductive.recs[{r_idx}].numIndices", lineno)
                    req_nonneg_int(rr["numMotives"], f"inductive.recs[{r_idx}].numMotives", lineno)
                    req_nonneg_int(rr["numMinors"], f"inductive.recs[{r_idx}].numMinors", lineno)
                    req_bool(rr["k"], f"inductive.recs[{r_idx}].k", lineno)
                    req_bool(rr["isUnsafe"], f"inductive.recs[{r_idx}].isUnsafe", lineno)
                    rules = rr["rules"]
                    require(isinstance(rules, list), f"Bad inductive.recs[{r_idx}].rules at line {lineno}")
                    for rl_idx, rl in enumerate(rules):
                        req_exact_keys(rl, {"ctor", "nfields", "rhs"}, f"inductive.recs[{r_idx}].rules[{rl_idx}]", lineno)
                        cid = req_name_ref(rl["ctor"], names, f"inductive.recs[{r_idx}].rules[{rl_idx}].ctor", lineno)
                        decl_refs_to_resolve.append((names[cid], f"inductive.recs[{r_idx}].rules[{rl_idx}].ctor", lineno))
                        req_nonneg_int(rl["nfields"], f"inductive.recs[{r_idx}].rules[{rl_idx}].nfields", lineno)
                        req_expr_ref(rl["rhs"], exprs, f"inductive.recs[{r_idx}].rules[{rl_idx}].rhs", lineno)
                    register_decl(nid, "rec", lineno)
                    rec_count += 1

    require(saw_meta, "Empty NDJSON export (missing initial meta header)")

    for ref_name, label, lineno in decl_refs_to_resolve:
        require(
            ref_name in declared_names,
            f"Unresolved declaration reference {ref_name!r} in {label} at line {lineno}",
        )

    bad_axioms = found_axioms - ALLOWED_AXIOMS
    require(not bad_axioms, f"Unpermitted axioms in NDJSON export: {sorted(bad_axioms)}")
    missing = [targets[i] for i, tt in enumerate(target_tuples) if tt not in found_thms]
    require(not missing, f"Missing target theorems in NDJSON export: {missing}")
    missing_defs = [def_targets[i] for i, dtt in enumerate(def_target_tuples) if dtt not in found_defs]
    require(not missing_defs, f"Missing target definitions in NDJSON export: {missing_defs}")

    lib_thms_total = 0
    lib_defs_total = 0
    if env_inventory_path is not None:
        user_decls, all_decls, _ = load_env_inventory(env_inventory_path)
        miss_lib_thms = []
        miss_lib_defs = []
        kind_mismatches = []
        for ntup, (ekind, emod) in user_decls.items():
            if ekind == "thm":
                lib_thms_total += 1
            else:
                lib_defs_total += 1
            if ntup not in ndjson_decl_kinds:
                if ekind == "thm":
                    miss_lib_thms.append((emod, ntup))
                else:
                    miss_lib_defs.append((emod, ntup))
            elif ndjson_decl_kinds[ntup] != ekind:
                kind_mismatches.append((ntup, ekind, ndjson_decl_kinds[ntup]))
        require(
            not miss_lib_thms,
            f"Incomplete compiled-env library theorem export in NDJSON: missing {len(miss_lib_thms)} ({miss_lib_thms[:10]})",
        )
        require(
            not miss_lib_defs,
            f"Incomplete compiled-env library definition export in NDJSON: missing {len(miss_lib_defs)} ({miss_lib_defs[:10]})",
        )
        require(
            not kind_mismatches,
            f"Compiled-env vs NDJSON declaration kind mismatch: {kind_mismatches[:10]}",
        )
        for nd_name, nd_kind in ndjson_decl_kinds.items():
            if _is_library_constant_tuple(nd_name):
                require(
                    nd_name in all_decls,
                    f"Phantom library declaration in NDJSON absent from compiled env: {nd_name!r} ({nd_kind})",
                )
                exp_kind, _ = all_decls[nd_name]
                require(
                    exp_kind == nd_kind,
                    f"Compiled-env vs NDJSON declaration kind mismatch for {nd_name!r}: env={exp_kind!r}, ndjson={nd_kind!r}",
                )

    return (
        len(seen_targets),
        len(seen_def_targets),
        lib_thms_total,
        lib_defs_total,
        len(found_axioms),
        len(declared_names),
        ctor_count,
        rec_count,
        quot_count,
    )


def main():
    args = sys.argv[1:]
    if len(args) < 2:
        raise RuntimeError(
            "Usage: check_ndjson_export.py <ndjson_file> [--def-target <name> ...] [--env-inventory <json>] <target1> [<target2> ...]"
        )
    ndjson_path = args[0]
    def_targets = []
    env_inventory_path = None
    targets = []
    i = 1
    while i < len(args):
        if args[i] == "--def-target":
            require(i + 1 < len(args), "--def-target requires an argument")
            def_targets.append(args[i + 1])
            i += 2
        elif args[i] == "--env-inventory":
            require(i + 1 < len(args), "--env-inventory requires an argument")
            env_inventory_path = args[i + 1]
            i += 2
        else:
            targets.append(args[i])
            i += 1
    (
        n_targets, n_def_targets, lib_thms, lib_defs,
        n_axioms, n_decls, n_ctors, n_recs, n_quots,
    ) = validate_ndjson_export(ndjson_path, targets, def_targets=def_targets, env_inventory_path=env_inventory_path)
    n_top_level = n_decls - (n_ctors + n_recs + n_quots)
    print(
        f"NDJSON_STRUCTURAL_EXPORT_OK: {n_targets}/{n_targets} distinct target thms, "
        f"{n_def_targets}/{n_def_targets} def targets verified, "
        f"library_thms={lib_thms}/{lib_thms}, library_defs={lib_defs}/{lib_defs}, "
        f"axioms={n_axioms} (allowlist-checked), unique_decls={n_decls}, "
        f"top_level={n_top_level}, ctors={n_ctors}, recs={n_recs}, quots={n_quots}"
    )


if __name__ == "__main__":
    main()

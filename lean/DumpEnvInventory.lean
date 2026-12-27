/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Compiled Lean 4.36.0 environment inventory & complete-library axiom auditor:
  Imports `KStrongThresholdCert` (including the umbrella module and all 12 submodules),
  audits EVERY compiled constant across all `KStrongThresholdCert*` modules for forbidden
  declaration kinds (`axiom`/`opaque`/`quot`) and unpermitted axioms outside
  `{propext, Classical.choice, Quot.sound}`, and emits a canonical JSON inventory of
  all user declarations (`thm`/`def`/`inductive`) and all module constants for exact
  bijection verification in `verifiers/check_ndjson_export.py`.
-/
import Lean
import KStrongThresholdCert

open Lean

private def isTargetMod (m : Name) : Bool :=
  m == `KStrongThresholdCert || m.getRoot == `KStrongThresholdCert

private def nameToTaggedJson (n : Name) : Json :=
  let rec go : Name → List Json
    | .anonymous => []
    | .str p s => go p ++ [Json.arr #[Json.str "str", Json.str s]]
    | .num p k => go p ++ [Json.arr #[Json.str "num", Json.num k]]
  Json.arr (go n).toArray

private def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut mods : Array String := #[]
  let mut userDecls : Array (String × Json) := #[]
  let mut allDecls : Array (String × Json) := #[]
  for idx in [:env.header.moduleNames.size] do
    let mname := env.header.moduleNames[idx]!
    if isTargetMod mname then
      mods := mods.push mname.toString
      let mdata := env.header.moduleData[idx]!
      for cname in mdata.constNames do
        let some cinfo := env.find? cname | continue
        let k := kindOf cinfo
        if k == "axiom" || k == "opaque" || k == "quot" then
          throwError s!"ENV_INVENTORY_FORBIDDEN_KIND: {k} in module {mname}: {cname}"
        let axs ← collectAxioms cname
        let mut axStrs : Array String := #[]
        for ax in axs do
          if !allowed.contains ax then
            throwError s!"ENV_INVENTORY_UNPERMITTED_AXIOM: {cname} depends on {ax}"
          axStrs := axStrs.push ax.toString
        let axSorted := axStrs.qsort (· < ·)
        let entryAll := Json.mkObj [
          ("kind", Json.str k),
          ("module", Json.str mname.toString),
          ("name", nameToTaggedJson cname)
        ]
        allDecls := allDecls.push (cname.toString, entryAll)
        let hasRange := (← findDeclarationRanges? cname).isSome
        if hasRange && k != "ctor" && k != "rec" &&
           !env.isProjectionFn cname && !isAuxRecursor env cname && !isNoConfusion env cname then
          let entryUser := Json.mkObj [
            ("axioms", Json.arr (axSorted.map Json.str)),
            ("kind", Json.str k),
            ("module", Json.str mname.toString),
            ("name", nameToTaggedJson cname)
          ]
          userDecls := userDecls.push (cname.toString, entryUser)
  let modsSorted := mods.qsort (· < ·)
  let userSorted := (userDecls.qsort (fun a b => a.1 < b.1)).map (·.2)
  let allSorted := (allDecls.qsort (fun a b => a.1 < b.1)).map (·.2)
  let payload := Json.mkObj [
    ("all_const_count", Json.num allSorted.size),
    ("all_module_decls", Json.arr allSorted),
    ("library_modules", Json.arr (modsSorted.map Json.str)),
    ("user_decls", Json.arr userSorted)
  ]
  IO.println payload.compress

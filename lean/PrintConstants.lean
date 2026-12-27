/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Lean-evaluated constant export script (used by dual independent verifiers so
parameters are checked against compiled Lean definitions, never brittle regexes).
-/
import KStrongThresholdCert

#eval IO.println s!"n0_threshold={KStrongThresholdCert.n0_threshold}"
#eval IO.println s!"K_part={KStrongThresholdCert.K_part}"
#eval IO.println s!"C_reg1={KStrongThresholdCert.C_reg1}"
#eval IO.println s!"Lambda_reg1={KStrongThresholdCert.Lambda_reg1}"
#eval IO.println s!"R_reg1={KStrongThresholdCert.R_reg1}"
#eval IO.println s!"C_reg2={KStrongThresholdCert.C_reg2}"
#eval IO.println s!"Lambda_reg2={KStrongThresholdCert.Lambda_reg2}"
#eval IO.println s!"R_reg2={KStrongThresholdCert.R_reg2}"
#eval IO.println s!"T_disagree={KStrongThresholdCert.T_disagree}"

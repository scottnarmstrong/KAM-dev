/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TPP.Main
public import LG00Audit.TPP.Fields
public import LG00Audit.Congr
public import KAM.CertificateSharp.Packed.CertCongr

/-!
# LG00 TPP: the static check and the Hamiltonian bounds of LG00's audited certificate

`conf_static` and `conf_hamBounds` of `LG00.TPP.Main` about LG00's audited certificate, carried
over by the congruence lemmas on the fields the two checks read (`Fields`); no check is evaluated.
-/

@[expose] public noncomputable section

namespace LG00Audit.TPP

open KAM KAM.Certificate

/-- `conf_static` about LG00's audited certificate. -/
theorem conf_static_audited : checkStatic LG00.TPP.Audited.lg00Cert = true :=
  (checkStatic_congr params_eq freqBox_eq centre_eq radius_eq weight_eq expHalvings_eq expOrder_eq
    weightH_eq piEnc_eq).symm.trans LG00.TPP.conf_static

/-- `conf_hamBounds` about LG00's audited certificate. -/
theorem conf_hamBounds_audited : checkHamBounds LG00.TPP.Audited.lg00Cert = true :=
  (KAM.CertificateSharp.Packed.checkHamBounds_congr ham_eq weightH_eq centre_eq radius_eq
    expOrder_eq (congrArg CertParams.M params_eq)).symm.trans LG00.TPP.conf_hamBounds

end LG00Audit.TPP

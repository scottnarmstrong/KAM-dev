/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TPP.Data.Cert
public import LG00Audit.TPP.CertAudited

/-!
# LG00 TPP: the release's certificate is LG00's audited one without advice and witnesses

`LG00.TPP.lg00Cert` (the release) and `LG00.TPP.Audited.lg00Cert`
(LG00's audited certificate, `LG00Audit.TPP.CertAudited`) have the same fields, by `rfl`,
except the advice of the two model configurations, which the release empties, and the
witnesses, which it drops (owner decision of 2 Nov 2026). No statement reads them.
-/

@[expose] public noncomputable section

namespace LG00Audit.TPP

open KAM KAM.Certificate

theorem params_eq : LG00.TPP.lg00Cert.params = LG00.TPP.Audited.lg00Cert.params := rfl

theorem ham_eq : LG00.TPP.lg00Cert.ham = LG00.TPP.Audited.lg00Cert.ham := rfl

theorem weightH_eq : LG00.TPP.lg00Cert.weightH = LG00.TPP.Audited.lg00Cert.weightH := rfl

theorem centre_eq : LG00.TPP.lg00Cert.centre = LG00.TPP.Audited.lg00Cert.centre := rfl

theorem radius_eq : LG00.TPP.lg00Cert.radius = LG00.TPP.Audited.lg00Cert.radius := rfl

theorem freqBox_eq : LG00.TPP.lg00Cert.freqBox = LG00.TPP.Audited.lg00Cert.freqBox := rfl

theorem emb_eq : LG00.TPP.lg00Cert.emb = LG00.TPP.Audited.lg00Cert.emb := rfl

theorem weight_eq : LG00.TPP.lg00Cert.weight = LG00.TPP.Audited.lg00Cert.weight := rfl

theorem gramInv_eq : LG00.TPP.lg00Cert.gramInv = LG00.TPP.Audited.lg00Cert.gramInv := rfl

theorem torsInv_eq : LG00.TPP.lg00Cert.torsInv = LG00.TPP.Audited.lg00Cert.torsInv := rfl

theorem piEnc_eq : LG00.TPP.lg00Cert.piEnc = LG00.TPP.Audited.lg00Cert.piEnc := rfl

theorem expHalvings_eq :
    LG00.TPP.lg00Cert.expHalvings = LG00.TPP.Audited.lg00Cert.expHalvings :=
  rfl

theorem expOrder_eq : LG00.TPP.lg00Cert.expOrder = LG00.TPP.Audited.lg00Cert.expOrder := rfl

/-- The model configuration, its advice emptied. -/
theorem cfgFull_eq :
    LG00.TPP.lg00Cert.cfgFull = { LG00.TPP.Audited.lg00Cert.cfgFull with advice := [] } :=
  rfl

/-- The model configuration, its advice emptied. -/
theorem cfgLow_eq :
    LG00.TPP.lg00Cert.cfgLow = { LG00.TPP.Audited.lg00Cert.cfgLow with advice := [] } :=
  rfl

/-- No witnesses. -/
theorem wit_eq : LG00.TPP.lg00Cert.wit = ⟨[], [], [], []⟩ := rfl

end LG00Audit.TPP

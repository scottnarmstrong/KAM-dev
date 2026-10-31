/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.T1908
public import KAM.LG00Cert.Gram.T80
public import KAM.LG00Cert.Torsion.T125
public import KAM.LG00Cert.Torsion.T190
public import KAM.LG00Cert.Torsion.T218
public import KAM.LG00Cert.Torsion.T244
public import KAM.LG00Cert.Torsion.T296
public import KAM.LG00Cert.Torsion.T361
public import KAM.LG00Cert.Torsion.T475
public import KAM.LG00Cert.Torsion.T540
public import KAM.LG00Cert.Torsion.T568
public import KAM.LG00Cert.Torsion.T60
public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatQ
public import KAM.CertificateSharp.V2.RouteAll
public import KAM.LG00Cert.Pilot.JetBridge
public import KAM.LG00Cert.Kernel.StageTwo
public import KAM.CertificateSharp.Kernel.Stage

/-!
# LG00-CERT final: the torsion (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00TEps_eq : gramInvRadius lg00GramDB = some lg00TEps := by
  decide +kernel

theorem lg00TMs_eq :
    (torsionSlots 2 lg00Jet).map (fun i => (lg00CkptLow.slotPair lg00Cert.weight i).1) = lg00TMs :=
  eq_of_modelsBeq (by decide +kernel)

/-- The torsion matrix of the certificate (the stages `[4,8]`, `[4,9]` and the frequency column). -/
noncomputable def lg00TT : ModelMatrix LGF :=
  buildMat (2 + 1) (2 + 1) fun i j =>
    if i < 2 then (if j < 2 then modelMatrixEntry lg00TS8 i j
      else freqModel 2 lg00Cert.freqBox lg00Cert.params.s i)
    else (if j < 2 then modelMatrixEntry lg00TS9 0 j else zeroModel)

theorem lg00TorsionModels :
    torsionModels 2 lg00Cert.ham lg00Cert.emb lg00Cert.wit lg00Cert.gramInv lg00GramDB
      lg00Cert.freqBox
      lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc = some lg00TT :=
  torsionModels_eq_of_stages 2 lg00Cert.ham lg00Cert.emb lg00Cert.wit lg00Cert.gramInv lg00GramDB
    lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc lg00TEps_eq
    (by rw [show lg00Cert.ham.jet = lg00Jet from lg00Ham_jet, lg00ComposeLow, lg00TMs_eq])
    rfl rfl rfl lg00TStage_0 lg00TStage_1 lg00TStage_2 lg00TStage_3 lg00TStage_4 lg00TStage_5
    lg00TStage_6 lg00TStage_7 lg00TStage_8 lg00TStage_9

theorem lg00_checkTorsion : checkTorsion lg00Cert = true :=
  (checkTorsion_eq_of lg00GramCheck lg00TorsionModels).trans (by decide +kernel)

end KAM.LG00Cert

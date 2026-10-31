/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.Torsion
public import KAM.LG00Cert.Final.Wit

/-!
# LG00-CERT final: the frame bounds of N (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_frameN : checkFrameN lg00Cert lg00RW.R.bN lg00RW.R.bNt = true :=
  (checkFrameN_eq_of lg00GramCheck lg00TEps_eq (frameNModels_eq_of_stage 2 lg00Cert.emb
    lg00Cert.gramInv lg00TEps lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc rfl rfl
      lg00TStage_0)).trans (by decide +kernel)

end KAM.LG00Cert

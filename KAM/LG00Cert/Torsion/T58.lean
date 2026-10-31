/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatK
public import KAM.LG00Cert.FormatQ
public import KAM.LG00Cert.Kernel.DecodeChunks
public import KAM.LG00Cert.Kernel.Ranges
public import KAM.LG00Cert.Torsion.D0
public import KAM.LG00Cert.Torsion.D1

/-!
# LG00 Torsion stage, module 58 (generated)

Pieces: Gs0_31_1_3_0 (group), Gs0_31_1_3_1 (group), Cs0_31_1_3_0 (chunk), Cs0_31_1_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s0_31_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 0, 3, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_31_1_3_1 :
    groupOk lg00Cert.cfgLow [4, 0, 3, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      3 [1] = true := by
  decide +kernel

theorem lg00TorsionCk_s0_31_1_3_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 0, 3, 1, 1] 3 76 0 lg00TorsionCh_s0_31_1_3_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s0_31_1_3_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 0, 3, 1, 1] 3 76 1500 lg00TorsionCh_s0_31_1_3_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

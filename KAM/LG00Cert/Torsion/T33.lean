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

/-!
# LG00 Torsion stage, module 33 (generated)

Pieces: Gs0_20_0_3_1 (group), Gs0_20_0_3_2 (group), Cs0_20_0_3_0 (chunk), Cs0_20_0_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s0_20_0_3_1 :
    groupOk lg00Cert.cfgLow [4, 0, 2, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      3 [1] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_20_0_3_2 :
    groupOk lg00Cert.cfgLow [4, 0, 2, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      3 [2] = true := by
  decide +kernel

theorem lg00TorsionCk_s0_20_0_3_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 0, 2, 0, 0] 3 78 0 lg00TorsionCh_s0_20_0_3_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s0_20_0_3_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 0, 2, 0, 0] 3 78 1500 lg00TorsionCh_s0_20_0_3_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

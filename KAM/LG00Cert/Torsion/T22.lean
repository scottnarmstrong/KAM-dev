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
# LG00 Torsion stage, module 22 (generated)

Pieces: Gs0_10_1_2_0 (group), Rs0_10_1_2 (part), Cvs0_10_1_3 (decide), Gs0_10_1_3_0 (group),
  Rs0_10_1_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s0_10_1_2_0 :
    groupOk lg00Cert.cfgLow [4, 0, 1, 0, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_10_1_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 0, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_10_1_3 :
    coverOk lg00Cert.cfgLow [4, 0, 1, 0, 1] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_10_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 0, 1, 0, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_10_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 0, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

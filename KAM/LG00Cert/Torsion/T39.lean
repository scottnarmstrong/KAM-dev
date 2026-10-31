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
# LG00 Torsion stage, module 39 (generated)

Pieces: Cvs0_21_0_0 (decide), Gs0_21_0_0_0 (group), Rs0_21_0_0 (part), Cvs0_21_0_1 (decide),
  Gs0_21_0_1_0 (group), Rs0_21_0_1 (part), Cvs0_21_0_2 (decide), Gs0_21_0_2_0 (group), Rs0_21_0_2
  (part), Cvs0_21_0_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCv_s0_21_0_0 :
    coverOk lg00Cert.cfgLow [4, 0, 2, 1, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_21_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 0, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_21_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_21_0_1 :
    coverOk lg00Cert.cfgLow [4, 0, 2, 1, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_21_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 0, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_21_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_21_0_2 :
    coverOk lg00Cert.cfgLow [4, 0, 2, 1, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_21_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 0, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_21_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_21_0_3 :
    coverOk lg00Cert.cfgLow [4, 0, 2, 1, 0] 3 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert

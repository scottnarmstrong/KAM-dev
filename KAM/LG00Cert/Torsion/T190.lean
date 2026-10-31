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
public import KAM.LG00Cert.Kernel.StageTwo
public import KAM.LG00Cert.Torsion.D0
public import KAM.LG00Cert.Torsion.D1
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.T189

/-!
# LG00 Torsion stage, module 190 (generated)

Pieces: S2 (stage), Cvs3_00_0_0 (decide), Gs3_00_0_0_0 (group), Rs3_00_0_0 (part), Cvs3_00_0_1
  (decide), Gs3_00_0_1_0 (group), Rs3_00_0_1 (part), Cvs3_00_0_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TStage_2 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 2] 2 (2 + 2) 2
      (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc))
      (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc) = lg00TS2 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_two (forall_lt_two lg00TE_2_0_0 lg00TE_2_0_1) (forall_lt_two lg00TE_2_1_0
      lg00TE_2_1_1))

theorem lg00TorsionCv_s3_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 3, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s3_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 3, 0, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s3_00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 3, 0, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s3_00_0_1 :
    coverOk lg00Cert.cfgLow [4, 3, 0, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s3_00_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 3, 0, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s3_00_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 3, 0, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s3_00_0_2 :
    coverOk lg00Cert.cfgLow [4, 3, 0, 0, 0] 2 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert

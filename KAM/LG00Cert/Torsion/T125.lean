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
public import KAM.LG00Cert.Torsion.T124

/-!
# LG00 Torsion stage, module 125 (generated)

Pieces: S1 (stage), Cvs2_00_0_0 (decide), Gs2_00_0_0_0 (group), Rs2_00_0_0 (part), Cvs2_00_0_1
  (decide), Gs2_00_0_1_0 (group), Rs2_00_0_1 (part), Cvs2_00_0_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TStage_1 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 1] 2 (2 + 2) 2
      (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) (dkModels 2 lg00Cert.emb lg00Cert.weight
      lg00Cert.piEnc) = lg00TS1 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_two (forall_lt_two lg00TE_1_0_0 lg00TE_1_0_1) (forall_lt_two lg00TE_1_1_0
      lg00TE_1_1_1))

theorem lg00TorsionCv_s2_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 2, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 2, 0, 0, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 0 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s2_00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 0, 0, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 0 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s2_00_0_1 :
    coverOk lg00Cert.cfgLow [4, 2, 0, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_00_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 2, 0, 0, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 0 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s2_00_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 0, 0, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 0 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s2_00_0_2 :
    coverOk lg00Cert.cfgLow [4, 2, 0, 0, 0] 2 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert

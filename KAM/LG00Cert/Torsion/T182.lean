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
public import KAM.LG00Cert.Torsion.D3

/-!
# LG00 Torsion stage, module 182 (generated)

Pieces: Gs2_11_2_1_0 (group), Rs2_11_2_1 (part), Cvs2_11_2_2 (decide), Gs2_11_2_2_0 (group),
  Rs2_11_2_2 (part), Cvs2_11_2_3 (decide), Gs2_11_2_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s2_11_2_1_0 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 1, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 1).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s2_11_2_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 1, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 1).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s2_11_2_2 :
    coverOk lg00Cert.cfgLow [4, 2, 1, 1, 2] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_11_2_2_0 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 1, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s2_11_2_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 1, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s2_11_2_3 :
    coverOk lg00Cert.cfgLow [4, 2, 1, 1, 2] 3 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_11_2_3_0 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 1, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 1).poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert

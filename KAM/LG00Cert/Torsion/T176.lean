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
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.T175

/-!
# LG00 Torsion stage, module 176 (generated)

Pieces: Cs2_11_0_2_3 (chunk), Cs2_11_0_2_4 (chunk), Hs2_11_0_2 (head), Rs2_11_0_2 (part),
  Cvs2_11_0_3 (decide), Gs2_11_0_3_0 (group), Rs2_11_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s2_11_0_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 1, 0] 2 84 4500 lg00TorsionCh_s2_11_0_2_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s2_11_0_2_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 1, 0] 2 84 6000 lg00TorsionCh_s2_11_0_2_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s2_11_0_2 :
    partHeadOk lg00Cert.cfgLow [4, 2, 1, 1, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 1).poly)
      2 128 84 0 (chunksLen [lg00TorsionCh_s2_11_0_2_0, lg00TorsionCh_s2_11_0_2_1,
        lg00TorsionCh_s2_11_0_2_2, lg00TorsionCh_s2_11_0_2_3, lg00TorsionCh_s2_11_0_2_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s2_11_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 1, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 1).poly)
      2 = some (chunksPart lg00Cert.weight 128 84 [lg00TorsionCh_s2_11_0_2_0,
        lg00TorsionCh_s2_11_0_2_1, lg00TorsionCh_s2_11_0_2_2, lg00TorsionCh_s2_11_0_2_3,
        lg00TorsionCh_s2_11_0_2_4]) :=
  realPart_of_chunks lg00TorsionHd_s2_11_0_2 (ChunksOk.cons lg00TorsionCk_s2_11_0_2_0
    (ChunksOk.cons lg00TorsionCk_s2_11_0_2_1 (ChunksOk.cons lg00TorsionCk_s2_11_0_2_2
    (ChunksOk.cons lg00TorsionCk_s2_11_0_2_3 (ChunksOk.cons lg00TorsionCk_s2_11_0_2_4
    ChunksOk.nil)))))

theorem lg00TorsionCv_s2_11_0_3 :
    coverOk lg00Cert.cfgLow [4, 2, 1, 1, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_11_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 1, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s2_11_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 1, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 0).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 1).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

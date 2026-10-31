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
public import KAM.LG00Cert.Torsion.T28

/-!
# LG00 Torsion stage, module 29 (generated)

Pieces: Cs0_11_1_0_2 (chunk), Cs0_11_1_0_3 (chunk), Hs0_11_1_0 (head), Rs0_11_1_0 (part),
  Cvs0_11_1_1 (decide), Gs0_11_1_1_0 (group), Rs0_11_1_1 (part), Cvs0_11_1_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s0_11_1_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 0, 1, 1, 1] 0 76 3000 lg00TorsionCh_s0_11_1_0_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s0_11_1_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 0, 1, 1, 1] 0 76 4500 lg00TorsionCh_s0_11_1_0_3 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s0_11_1_0 :
    partHeadOk lg00Cert.cfgLow [4, 0, 1, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      0 128 76 0 (chunksLen [lg00TorsionCh_s0_11_1_0_0, lg00TorsionCh_s0_11_1_0_1,
        lg00TorsionCh_s0_11_1_0_2, lg00TorsionCh_s0_11_1_0_3]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_11_1_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      0 = some (chunksPart lg00Cert.weight 128 76 [lg00TorsionCh_s0_11_1_0_0,
        lg00TorsionCh_s0_11_1_0_1, lg00TorsionCh_s0_11_1_0_2, lg00TorsionCh_s0_11_1_0_3]) :=
  realPart_of_chunks lg00TorsionHd_s0_11_1_0 (ChunksOk.cons lg00TorsionCk_s0_11_1_0_0
    (ChunksOk.cons lg00TorsionCk_s0_11_1_0_1 (ChunksOk.cons lg00TorsionCk_s0_11_1_0_2
    (ChunksOk.cons lg00TorsionCk_s0_11_1_0_3 ChunksOk.nil))))

theorem lg00TorsionCv_s0_11_1_1 :
    coverOk lg00Cert.cfgLow [4, 0, 1, 1, 1] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_11_1_1_0 :
    groupOk lg00Cert.cfgLow [4, 0, 1, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_11_1_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_11_1_2 :
    coverOk lg00Cert.cfgLow [4, 0, 1, 1, 1] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

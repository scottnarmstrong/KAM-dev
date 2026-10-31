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
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T284

/-!
# LG00 Torsion stage, module 285 (generated)

Pieces: Cs5_30_0_0_3 (chunk), Hs5_30_0_0 (head), Rs5_30_0_0 (part), Cvs5_30_0_1 (decide),
  Gs5_30_0_1_0 (group), Rs5_30_0_1 (part), Cvs5_30_0_2 (decide), Gs5_30_0_2_0 (group), Rs5_30_0_2
  (part), Cvs5_30_0_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s5_30_0_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 5, 3, 0, 0] 0 72 4500 lg00TorsionCh_s5_30_0_0_3 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s5_30_0_0 :
    partHeadOk lg00Cert.cfgLow [4, 5, 3, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 128 72 0 (chunksLen [lg00TorsionCh_s5_30_0_0_0, lg00TorsionCh_s5_30_0_0_1,
        lg00TorsionCh_s5_30_0_0_2, lg00TorsionCh_s5_30_0_0_3]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_30_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 3, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 = some (chunksPart lg00Cert.weight 128 72 [lg00TorsionCh_s5_30_0_0_0,
        lg00TorsionCh_s5_30_0_0_1, lg00TorsionCh_s5_30_0_0_2, lg00TorsionCh_s5_30_0_0_3]) :=
  realPart_of_chunks lg00TorsionHd_s5_30_0_0 (ChunksOk.cons lg00TorsionCk_s5_30_0_0_0
    (ChunksOk.cons lg00TorsionCk_s5_30_0_0_1 (ChunksOk.cons lg00TorsionCk_s5_30_0_0_2
    (ChunksOk.cons lg00TorsionCk_s5_30_0_0_3 ChunksOk.nil))))

theorem lg00TorsionCv_s5_30_0_1 :
    coverOk lg00Cert.cfgLow [4, 5, 3, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_30_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 5, 3, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_30_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 3, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s5_30_0_2 :
    coverOk lg00Cert.cfgLow [4, 5, 3, 0, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_30_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 5, 3, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_30_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 3, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s5_30_0_3 :
    coverOk lg00Cert.cfgLow [4, 5, 3, 0, 0] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

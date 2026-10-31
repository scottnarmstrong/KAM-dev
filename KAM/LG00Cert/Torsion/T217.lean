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
public import KAM.LG00Cert.Torsion.T216

/-!
# LG00 Torsion stage, module 217 (generated)

Pieces: Hs3_11_1_2 (head), Rs3_11_1_2 (part), Cvs3_11_1_3 (decide), Gs3_11_1_3_0 (group),
  Rs3_11_1_3 (part), Vs3_11_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionHd_s3_11_1_2 :
    partHeadOk lg00Cert.cfgLow [4, 3, 1, 1, 1]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
        1).poly)
      2 128 69 0 (chunksLen [lg00TorsionCh_s3_11_1_2_0, lg00TorsionCh_s3_11_1_2_1,
        lg00TorsionCh_s3_11_1_2_2, lg00TorsionCh_s3_11_1_2_3]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s3_11_1_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 1]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
        1).poly)
      2 = some (chunksPart lg00Cert.weight 128 69 [lg00TorsionCh_s3_11_1_2_0,
        lg00TorsionCh_s3_11_1_2_1, lg00TorsionCh_s3_11_1_2_2, lg00TorsionCh_s3_11_1_2_3]) :=
  realPart_of_chunks lg00TorsionHd_s3_11_1_2 (ChunksOk.cons lg00TorsionCk_s3_11_1_2_0
    (ChunksOk.cons lg00TorsionCk_s3_11_1_2_1 (ChunksOk.cons lg00TorsionCk_s3_11_1_2_2
    (ChunksOk.cons lg00TorsionCk_s3_11_1_2_3 ChunksOk.nil))))

theorem lg00TorsionCv_s3_11_1_3 :
    coverOk lg00Cert.cfgLow [4, 3, 1, 1, 1] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s3_11_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 3, 1, 1, 1]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
        1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s3_11_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 1]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
        1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s3_11_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 1] (modelMatrixEntry (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 1 1) (modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc
      2 2 lg00TS1 lg00TS2) 1 1) ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 69
      [lg00TorsionCh_s3_11_1_2_0, lg00TorsionCh_s3_11_1_2_1, lg00TorsionCh_s3_11_1_2_2,
      lg00TorsionCh_s3_11_1_2_3]), ([], 0)]).map fun x => x.segBeq lg00TorsionPm_s3_11_1) = some
      true := by
  decide +kernel

end KAM.LG00Cert

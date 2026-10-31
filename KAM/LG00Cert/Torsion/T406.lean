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
public import KAM.LG00Cert.Torsion.D10
public import KAM.LG00Cert.Torsion.D11
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T405

/-!
# LG00 Torsion stage, module 406 (generated)

Pieces: Cs7_10_3_0_3 (chunk), Cs7_10_3_0_4 (chunk), Hs7_10_3_0 (head), Rs7_10_3_0 (part),
  Cvs7_10_3_1 (decide), Gs7_10_3_1_0 (group), Rs7_10_3_1 (part), Cvs7_10_3_2 (decide), Gs7_10_3_2_0
  (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s7_10_3_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 1, 0, 3] 0 79 4500 lg00TorsionCh_s7_10_3_0_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s7_10_3_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 1, 0, 3] 0 79 6000 lg00TorsionCh_s7_10_3_0_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s7_10_3_0 :
    partHeadOk lg00Cert.cfgLow [4, 7, 1, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      0 128 79 0 (chunksLen [lg00TorsionCh_s7_10_3_0_0, lg00TorsionCh_s7_10_3_0_1,
        lg00TorsionCh_s7_10_3_0_2, lg00TorsionCh_s7_10_3_0_3, lg00TorsionCh_s7_10_3_0_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s7_10_3_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 1, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      0 = some (chunksPart lg00Cert.weight 128 79 [lg00TorsionCh_s7_10_3_0_0,
        lg00TorsionCh_s7_10_3_0_1, lg00TorsionCh_s7_10_3_0_2, lg00TorsionCh_s7_10_3_0_3,
        lg00TorsionCh_s7_10_3_0_4]) :=
  realPart_of_chunks lg00TorsionHd_s7_10_3_0 (ChunksOk.cons lg00TorsionCk_s7_10_3_0_0
    (ChunksOk.cons lg00TorsionCk_s7_10_3_0_1 (ChunksOk.cons lg00TorsionCk_s7_10_3_0_2
    (ChunksOk.cons lg00TorsionCk_s7_10_3_0_3 (ChunksOk.cons lg00TorsionCk_s7_10_3_0_4
    ChunksOk.nil)))))

theorem lg00TorsionCv_s7_10_3_1 :
    coverOk lg00Cert.cfgLow [4, 7, 1, 0, 3] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_10_3_1_0 :
    groupOk lg00Cert.cfgLow [4, 7, 1, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_10_3_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 1, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s7_10_3_2 :
    coverOk lg00Cert.cfgLow [4, 7, 1, 0, 3] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_10_3_2_0 :
    groupOk lg00Cert.cfgLow [4, 7, 1, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert

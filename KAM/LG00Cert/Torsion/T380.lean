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
public import KAM.LG00Cert.Torsion.T379

/-!
# LG00 Torsion stage, module 380 (generated)

Pieces: Cs7_01_0_1_2 (chunk), Cs7_01_0_1_3 (chunk), Cs7_01_0_1_4 (chunk), Hs7_01_0_1 (head),
  Rs7_01_0_1 (part), Cvs7_01_0_2 (decide), Gs7_01_0_2_0 (group), Rs7_01_0_2 (part), Cvs7_01_0_3
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s7_01_0_1_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 0, 1, 0] 1 77 3000 lg00TorsionCh_s7_01_0_1_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s7_01_0_1_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 0, 1, 0] 1 77 4500 lg00TorsionCh_s7_01_0_1_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s7_01_0_1_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 0, 1, 0] 1 77 6000 lg00TorsionCh_s7_01_0_1_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s7_01_0_1 :
    partHeadOk lg00Cert.cfgLow [4, 7, 0, 1, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      1 128 77 77 (chunksLen [lg00TorsionCh_s7_01_0_1_0, lg00TorsionCh_s7_01_0_1_1,
        lg00TorsionCh_s7_01_0_1_2, lg00TorsionCh_s7_01_0_1_3, lg00TorsionCh_s7_01_0_1_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s7_01_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 1, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      1 = some (chunksPart lg00Cert.weight 128 77 [lg00TorsionCh_s7_01_0_1_0,
        lg00TorsionCh_s7_01_0_1_1, lg00TorsionCh_s7_01_0_1_2, lg00TorsionCh_s7_01_0_1_3,
        lg00TorsionCh_s7_01_0_1_4]) :=
  realPart_of_chunks lg00TorsionHd_s7_01_0_1 (ChunksOk.cons lg00TorsionCk_s7_01_0_1_0
    (ChunksOk.cons lg00TorsionCk_s7_01_0_1_1 (ChunksOk.cons lg00TorsionCk_s7_01_0_1_2
    (ChunksOk.cons lg00TorsionCk_s7_01_0_1_3 (ChunksOk.cons lg00TorsionCk_s7_01_0_1_4
    ChunksOk.nil)))))

theorem lg00TorsionCv_s7_01_0_2 :
    coverOk lg00Cert.cfgLow [4, 7, 0, 1, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_01_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 7, 0, 1, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_01_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 1, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s7_01_0_3 :
    coverOk lg00Cert.cfgLow [4, 7, 0, 1, 0] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

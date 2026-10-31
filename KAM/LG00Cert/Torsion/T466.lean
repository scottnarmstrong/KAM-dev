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
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8

/-!
# LG00 Torsion stage, module 466 (generated)

Pieces: Cs7_31_1_2_0 (chunk), Cs7_31_1_2_1 (chunk), Hs7_31_1_2 (head), Rs7_31_1_2 (part),
  Cvs7_31_1_3 (decide), Gs7_31_1_3_0 (group), Rs7_31_1_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s7_31_1_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 3, 1, 1] 2 49 0 lg00TorsionCh_s7_31_1_2_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s7_31_1_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 3, 1, 1] 2 49 1500 lg00TorsionCh_s7_31_1_2_1 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s7_31_1_2 :
    partHeadOk lg00Cert.cfgLow [4, 7, 3, 1, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 3 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      2 128 49 0 (chunksLen [lg00TorsionCh_s7_31_1_2_0, lg00TorsionCh_s7_31_1_2_1]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_31_1_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 3, 1, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 3 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      2 = some (chunksPart lg00Cert.weight 128 49 [lg00TorsionCh_s7_31_1_2_0,
        lg00TorsionCh_s7_31_1_2_1]) :=
  realPart_of_chunks lg00TorsionHd_s7_31_1_2 (ChunksOk.cons lg00TorsionCk_s7_31_1_2_0
    (ChunksOk.cons lg00TorsionCk_s7_31_1_2_1 ChunksOk.nil))

theorem lg00TorsionCv_s7_31_1_3 :
    coverOk lg00Cert.cfgLow [4, 7, 3, 1, 1] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_31_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 7, 3, 1, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 3 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_31_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 3, 1, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 3 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

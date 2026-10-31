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
public import KAM.LG00Cert.Torsion.D12
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T443

/-!
# LG00 Torsion stage, module 444 (generated)

Pieces: Cs7_21_2_3_2 (chunk), Cs7_21_2_3_3 (chunk), Cs7_21_2_3_4 (chunk), Hs7_21_2_3 (head),
  Rs7_21_2_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s7_21_2_3_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 2, 1, 2] 3 78 3000 lg00TorsionCh_s7_21_2_3_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s7_21_2_3_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 2, 1, 2] 3 78 4500 lg00TorsionCh_s7_21_2_3_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s7_21_2_3_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 2, 1, 2] 3 78 6000 lg00TorsionCh_s7_21_2_3_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s7_21_2_3 :
    partHeadOk lg00Cert.cfgLow [4, 7, 2, 1, 2]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1).poly)
      3 128 78 79 (chunksLen [lg00TorsionCh_s7_21_2_3_0, lg00TorsionCh_s7_21_2_3_1,
        lg00TorsionCh_s7_21_2_3_2, lg00TorsionCh_s7_21_2_3_3, lg00TorsionCh_s7_21_2_3_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s7_21_2_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 2, 1, 2]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1).poly)
      3 = some (chunksPart lg00Cert.weight 128 78 [lg00TorsionCh_s7_21_2_3_0,
        lg00TorsionCh_s7_21_2_3_1, lg00TorsionCh_s7_21_2_3_2, lg00TorsionCh_s7_21_2_3_3,
        lg00TorsionCh_s7_21_2_3_4]) :=
  realPart_of_chunks lg00TorsionHd_s7_21_2_3 (ChunksOk.cons lg00TorsionCk_s7_21_2_3_0
    (ChunksOk.cons lg00TorsionCk_s7_21_2_3_1 (ChunksOk.cons lg00TorsionCk_s7_21_2_3_2
    (ChunksOk.cons lg00TorsionCk_s7_21_2_3_3 (ChunksOk.cons lg00TorsionCk_s7_21_2_3_4
    ChunksOk.nil)))))

end KAM.LG00Cert

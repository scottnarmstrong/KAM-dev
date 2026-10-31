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
public import KAM.LG00Cert.Torsion.D14
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8

/-!
# LG00 Torsion stage, module 544 (generated)

Pieces: Gs9_00_1_1_1 (group), Cs9_00_1_1_0 (chunk), Cs9_00_1_1_1 (chunk), Hs9_00_1_1 (head),
  Rs9_00_1_1 (part), Cvs9_00_1_2 (decide), Gs9_00_1_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s9_00_1_1_1 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 0, 1]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      1 [1] = true := by
  decide +kernel

theorem lg00TorsionCk_s9_00_1_1_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 9, 0, 0, 1] 1 49 0 lg00TorsionCh_s9_00_1_1_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s9_00_1_1_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 9, 0, 0, 1] 1 49 1500 lg00TorsionCh_s9_00_1_1_1 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s9_00_1_1 :
    partHeadOk lg00Cert.cfgLow [4, 9, 0, 0, 1]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      1 128 49 0 (chunksLen [lg00TorsionCh_s9_00_1_1_0, lg00TorsionCh_s9_00_1_1_1]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_00_1_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 0, 1]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      1 = some (chunksPart lg00Cert.weight 128 49 [lg00TorsionCh_s9_00_1_1_0,
        lg00TorsionCh_s9_00_1_1_1]) :=
  realPart_of_chunks lg00TorsionHd_s9_00_1_1 (ChunksOk.cons lg00TorsionCk_s9_00_1_1_0
    (ChunksOk.cons lg00TorsionCk_s9_00_1_1_1 ChunksOk.nil))

theorem lg00TorsionCv_s9_00_1_2 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 0, 1] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_00_1_2_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 0, 1]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert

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
public import KAM.LG00Cert.Torsion.T554

/-!
# LG00 Torsion stage, module 555 (generated)

Pieces: Hs9_01_0_1 (head), Rs9_01_0_1 (part), Cvs9_01_0_2 (decide), Gs9_01_0_2_0 (group),
  Rs9_01_0_2 (part), Cvs9_01_0_3 (decide), Gs9_01_0_3_0 (group), Rs9_01_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionHd_s9_01_0_1 :
    partHeadOk lg00Cert.cfgLow [4, 9, 0, 1, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      1 128 46 0 (chunksLen [lg00TorsionCh_s9_01_0_1_0, lg00TorsionCh_s9_01_0_1_1]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_01_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      1 = some (chunksPart lg00Cert.weight 128 46 [lg00TorsionCh_s9_01_0_1_0,
        lg00TorsionCh_s9_01_0_1_1]) :=
  realPart_of_chunks lg00TorsionHd_s9_01_0_1 (ChunksOk.cons lg00TorsionCk_s9_01_0_1_0
    (ChunksOk.cons lg00TorsionCk_s9_01_0_1_1 ChunksOk.nil))

theorem lg00TorsionCv_s9_01_0_2 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 1, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_01_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 1, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_01_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s9_01_0_3 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 1, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_01_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 1, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_01_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

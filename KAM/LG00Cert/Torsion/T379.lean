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

/-!
# LG00 Torsion stage, module 379 (generated)

Pieces: Gs7_01_0_1_1 (group), Gs7_01_0_1_2 (group), Cs7_01_0_1_0 (chunk), Cs7_01_0_1_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s7_01_0_1_1 :
    groupOk lg00Cert.cfgLow [4, 7, 0, 1, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      1 [1] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_01_0_1_2 :
    groupOk lg00Cert.cfgLow [4, 7, 0, 1, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1).poly)
      1 [2] = true := by
  decide +kernel

theorem lg00TorsionCk_s7_01_0_1_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 0, 1, 0] 1 77 0 lg00TorsionCh_s7_01_0_1_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s7_01_0_1_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 0, 1, 0] 1 77 1500 lg00TorsionCh_s7_01_0_1_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

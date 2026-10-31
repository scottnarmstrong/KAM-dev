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

/-!
# LG00 Torsion stage, module 430 (generated)

Pieces: Gs7_20_2_3_1 (group), Gs7_20_2_3_2 (group), Cs7_20_2_3_0 (chunk), Cs7_20_2_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s7_20_2_3_1 :
    groupOk lg00Cert.cfgLow [4, 7, 2, 0, 2]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 0).poly)
      3 [1] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_20_2_3_2 :
    groupOk lg00Cert.cfgLow [4, 7, 2, 0, 2]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 0).poly)
      3 [2] = true := by
  decide +kernel

theorem lg00TorsionCk_s7_20_2_3_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 2, 0, 2] 3 79 0 lg00TorsionCh_s7_20_2_3_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s7_20_2_3_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 7, 2, 0, 2] 3 79 1500 lg00TorsionCh_s7_20_2_3_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

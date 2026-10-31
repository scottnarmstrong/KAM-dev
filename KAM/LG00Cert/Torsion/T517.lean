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
# LG00 Torsion stage, module 517 (generated)

Pieces: Gs8_10_2_0_2 (group), Cs8_10_2_0_0 (chunk), Cs8_10_2_0_1 (chunk), Cs8_10_2_0_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s8_10_2_0_2 :
    groupOk lg00Cert.cfgLow [4, 8, 1, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 2 0).poly)
      0 [2] = true := by
  decide +kernel

theorem lg00TorsionCk_s8_10_2_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 8, 1, 0, 2] 0 75 0 lg00TorsionCh_s8_10_2_0_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s8_10_2_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 8, 1, 0, 2] 0 75 1500 lg00TorsionCh_s8_10_2_0_1 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s8_10_2_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 8, 1, 0, 2] 0 75 3000 lg00TorsionCh_s8_10_2_0_2 =
      true := by
  decide +kernel

end KAM.LG00Cert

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

/-!
# LG00 Torsion stage, module 206 (generated)

Pieces: Gs3_10_0_2_1 (group), Cs3_10_0_2_0 (chunk), Cs3_10_0_2_1 (chunk), Cs3_10_0_2_2 (chunk),
  Cs3_10_0_2_3 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s3_10_0_2_1 :
    groupOk lg00Cert.cfgLow [4, 3, 1, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      2 [1] = true := by
  decide +kernel

theorem lg00TorsionCk_s3_10_0_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 3, 1, 0, 0] 2 70 0 lg00TorsionCh_s3_10_0_2_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s3_10_0_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 3, 1, 0, 0] 2 70 1500 lg00TorsionCh_s3_10_0_2_1 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s3_10_0_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 3, 1, 0, 0] 2 70 3000 lg00TorsionCh_s3_10_0_2_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s3_10_0_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 3, 1, 0, 0] 2 70 4500 lg00TorsionCh_s3_10_0_2_3 =
      true := by
  decide +kernel

end KAM.LG00Cert

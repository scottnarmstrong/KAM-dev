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

/-!
# LG00 Torsion stage, module 191 (generated)

Pieces: Gs3_00_0_2_0 (group), Gs3_00_0_2_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s3_00_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 3, 0, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPg_s3_00_0_2_1 :
    groupOk lg00Cert.cfgLow [4, 3, 0, 0, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        0).poly)
      2 [1] = true := by
  decide +kernel

end KAM.LG00Cert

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

/-!
# LG00 Torsion stage, module 0 (generated)

Pieces: Cvs0_00_0_0 (decide), Gs0_00_0_0_0 (group), Gs0_00_0_0_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCv_s0_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 0, 0, 0, 0] 0 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 0, 0, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_00_0_0_1 :
    groupOk lg00Cert.cfgLow [4, 0, 0, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 [1] = true := by
  decide +kernel

end KAM.LG00Cert

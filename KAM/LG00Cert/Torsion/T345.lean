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
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8

/-!
# LG00 Torsion stage, module 345 (generated)

Pieces: Rs6_30_0_0 (part), Cvs6_30_0_1 (decide), Gs6_30_0_1_0 (group), Gs6_30_0_1_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s6_30_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 3, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s6_30_0_1 :
    coverOk lg00Cert.cfgLow [4, 6, 3, 0, 0] 1 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00TorsionPg_s6_30_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 6, 3, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPg_s6_30_0_1_1 :
    groupOk lg00Cert.cfgLow [4, 6, 3, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      1 [1] = true := by
  decide +kernel

end KAM.LG00Cert

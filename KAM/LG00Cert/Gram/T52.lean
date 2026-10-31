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

/-!
# LG00 Gram stage, module 52 (generated)

Pieces: Cve11_3_0 (decide), Ge11_3_0_0 (group), Re11_3_0 (part), Cve11_3_1 (decide), Ge11_3_1_0
  (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramCv_e11_3_0 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 3] 0 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e11_3_0_0 :
    groupOk lg00Cert.cfgLow [3, 0, 1, 1, 3]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e11_3_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 3]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e11_3_1 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 3] 1 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00GramPg_e11_3_1_0 :
    groupOk lg00Cert.cfgLow [3, 0, 1, 1, 3]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert

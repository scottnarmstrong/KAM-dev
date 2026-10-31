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
# LG00 Gram stage, module 46 (generated)

Pieces: Re11_1_1 (part), Cve11_1_2 (decide), Ge11_1_2_0 (group), Re11_1_2 (part), Cve11_1_3
  (decide), Ge11_1_3_0 (group), Re11_1_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_e11_1_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e11_1_2 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 1] 2 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e11_1_2_0 :
    groupOk lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e11_1_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e11_1_3 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 1] 3 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e11_1_3_0 :
    groupOk lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e11_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

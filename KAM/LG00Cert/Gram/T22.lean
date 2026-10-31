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
# LG00 Gram stage, module 22 (generated)

Pieces: Re01_0_1 (part), Cve01_0_2 (decide), Ge01_0_2_0 (group), Re01_0_2 (part), Cve01_0_3
  (decide), Ge01_0_3_0 (group), Re01_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_e01_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 0]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e01_0_2 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 1, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e01_0_2_0 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 1, 0]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e01_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 0]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e01_0_3 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 1, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e01_0_3_0 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 1, 0]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e01_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 0]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

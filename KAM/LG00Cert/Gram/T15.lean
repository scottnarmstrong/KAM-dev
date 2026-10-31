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
public import KAM.LG00Cert.Gram.D0

/-!
# LG00 Gram stage, module 15 (generated)

Pieces: Ge00_3_1_1 (group), Ge00_3_1_2 (group), Ce00_3_1_0 (chunk), Ce00_3_1_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPg_e00_3_1_1 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 0, 3]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0).poly)
      1 [1] = true := by
  decide +kernel

theorem lg00GramPg_e00_3_1_2 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 0, 3]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0).poly)
      1 [2] = true := by
  decide +kernel

theorem lg00GramCk_e00_3_1_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 0, 0, 3] 1 90 0 lg00GramCh_e00_3_1_0 = true := by
  decide +kernel

theorem lg00GramCk_e00_3_1_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 0, 0, 3] 1 90 1500 lg00GramCh_e00_3_1_1 = true
    := by
  decide +kernel

end KAM.LG00Cert

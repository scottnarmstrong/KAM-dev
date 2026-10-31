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
# LG00 Gram stage, module 29 (generated)

Pieces: Ge01_2_1_0 (group), Ge01_2_1_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPg_e01_2_1_0 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00GramPg_e01_2_1_1 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      1 [1] = true := by
  decide +kernel

end KAM.LG00Cert

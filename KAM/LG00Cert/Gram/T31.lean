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
public import KAM.LG00Cert.Gram.D1
public import KAM.LG00Cert.Gram.T30

/-!
# LG00 Gram stage, module 31 (generated)

Pieces: Ce01_2_1_3 (chunk), Ce01_2_1_4 (chunk), Ce01_2_1_5 (chunk), He01_2_1 (head), Re01_2_1
  (part), Cve01_2_2 (decide), Ge01_2_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramCk_e01_2_1_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 0, 1, 2] 1 90 4500 lg00GramCh_e01_2_1_3 = true
    := by
  decide +kernel

theorem lg00GramCk_e01_2_1_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 0, 1, 2] 1 90 6000 lg00GramCh_e01_2_1_4 = true
    := by
  decide +kernel

theorem lg00GramCk_e01_2_1_5 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 0, 1, 2] 1 90 7500 lg00GramCh_e01_2_1_5 = true
    := by
  decide +kernel

theorem lg00GramHd_e01_2_1 :
    partHeadOk lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      1 128 90 0 (chunksLen [lg00GramCh_e01_2_1_0, lg00GramCh_e01_2_1_1, lg00GramCh_e01_2_1_2,
        lg00GramCh_e01_2_1_3, lg00GramCh_e01_2_1_4, lg00GramCh_e01_2_1_5]) = true := by
  decide +kernel

theorem lg00GramPrt_e01_2_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      1 = some (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e01_2_1_0, lg00GramCh_e01_2_1_1,
        lg00GramCh_e01_2_1_2, lg00GramCh_e01_2_1_3, lg00GramCh_e01_2_1_4, lg00GramCh_e01_2_1_5]) :=
  realPart_of_chunks lg00GramHd_e01_2_1 (ChunksOk.cons lg00GramCk_e01_2_1_0 (ChunksOk.cons
    lg00GramCk_e01_2_1_1 (ChunksOk.cons lg00GramCk_e01_2_1_2 (ChunksOk.cons lg00GramCk_e01_2_1_3
    (ChunksOk.cons lg00GramCk_e01_2_1_4 (ChunksOk.cons lg00GramCk_e01_2_1_5 ChunksOk.nil))))))

theorem lg00GramCv_e01_2_2 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 1, 2] 2 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e01_2_2_0 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert

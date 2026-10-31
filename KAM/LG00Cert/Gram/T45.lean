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
public import KAM.LG00Cert.Gram.D1
public import KAM.LG00Cert.Gram.T44

/-!
# LG00 Gram stage, module 45 (generated)

Pieces: Ce11_1_0_3 (chunk), Ce11_1_0_4 (chunk), Ce11_1_0_5 (chunk), He11_1_0 (head), Re11_1_0
  (part), Cve11_1_1 (decide), Ge11_1_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramCk_e11_1_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 1, 1, 1] 0 90 4500 lg00GramCh_e11_1_0_3 = true
    := by
  decide +kernel

theorem lg00GramCk_e11_1_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 1, 1, 1] 0 90 6000 lg00GramCh_e11_1_0_4 = true
    := by
  decide +kernel

theorem lg00GramCk_e11_1_0_5 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 0, 1, 1, 1] 0 90 7500 lg00GramCh_e11_1_0_5 = true
    := by
  decide +kernel

theorem lg00GramHd_e11_1_0 :
    partHeadOk lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      0 128 90 0 (chunksLen [lg00GramCh_e11_1_0_0, lg00GramCh_e11_1_0_1, lg00GramCh_e11_1_0_2,
        lg00GramCh_e11_1_0_3, lg00GramCh_e11_1_0_4, lg00GramCh_e11_1_0_5]) = true := by
  decide +kernel

theorem lg00GramPrt_e11_1_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      0 = some (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e11_1_0_0, lg00GramCh_e11_1_0_1,
        lg00GramCh_e11_1_0_2, lg00GramCh_e11_1_0_3, lg00GramCh_e11_1_0_4, lg00GramCh_e11_1_0_5]) :=
  realPart_of_chunks lg00GramHd_e11_1_0 (ChunksOk.cons lg00GramCk_e11_1_0_0 (ChunksOk.cons
    lg00GramCk_e11_1_0_1 (ChunksOk.cons lg00GramCk_e11_1_0_2 (ChunksOk.cons lg00GramCk_e11_1_0_3
    (ChunksOk.cons lg00GramCk_e11_1_0_4 (ChunksOk.cons lg00GramCk_e11_1_0_5 ChunksOk.nil))))))

theorem lg00GramCv_e11_1_1 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 1] 1 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e11_1_1_0 :
    groupOk lg00Cert.cfgLow [3, 0, 1, 1, 1]
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      ((dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1).poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert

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

/-!
# LG00 Gram stage, module 60 (generated)

Pieces: Cvt00_1_0 (decide), Gt00_1_0_0 (group), Ct00_1_0_0 (chunk), Ct00_1_0_1 (chunk), Ct00_1_0_2
  (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramCv_t00_1_0 :
    coverOk lg00Cert.cfgLow [3, 1, 0, 0, 1] 0 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t00_1_0_0 :
    groupOk lg00Cert.cfgLow [3, 1, 0, 0, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00GramCk_t00_1_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 0, 1] 0 65 0 lg00GramCh_t00_1_0_0 = true := by
  decide +kernel

theorem lg00GramCk_t00_1_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 0, 1] 0 65 1500 lg00GramCh_t00_1_0_1 = true
    := by
  decide +kernel

theorem lg00GramCk_t00_1_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 0, 1] 0 65 3000 lg00GramCh_t00_1_0_2 = true
    := by
  decide +kernel

end KAM.LG00Cert

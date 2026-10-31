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
public import KAM.LG00Cert.Gram.D2

/-!
# LG00 Gram stage, module 63 (generated)

Pieces: Gt01_0_0_0 (group), Gt01_0_0_1 (group), Ct01_0_0_0 (chunk), Ct01_0_0_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPg_t01_0_0_0 :
    groupOk lg00Cert.cfgLow [3, 1, 0, 1, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        1).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00GramPg_t01_0_0_1 :
    groupOk lg00Cert.cfgLow [3, 1, 0, 1, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        1).poly)
      0 [1] = true := by
  decide +kernel

theorem lg00GramCk_t01_0_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 1, 0] 0 66 0 lg00GramCh_t01_0_0_0 = true := by
  decide +kernel

theorem lg00GramCk_t01_0_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 1, 0] 0 66 1500 lg00GramCh_t01_0_0_1 = true
    := by
  decide +kernel

end KAM.LG00Cert

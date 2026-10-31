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
public import KAM.LG00Cert.Gram.T78

/-!
# LG00 Gram stage, module 79 (generated)

Pieces: Ht11_1_0 (head), Rt11_1_0 (part), Cvt11_1_1 (decide), Gt11_1_1_0 (group), Rt11_1_1 (part),
  Cvt11_1_2 (decide), Gt11_1_2_0 (group), Rt11_1_2 (part), Cvt11_1_3 (decide), Gt11_1_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramHd_t11_1_0 :
    partHeadOk lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      0 128 65 0 (chunksLen [lg00GramCh_t11_1_0_0, lg00GramCh_t11_1_0_1, lg00GramCh_t11_1_0_2]) =
        true := by
  decide +kernel

theorem lg00GramPrt_t11_1_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      0 = some (chunksPart lg00Cert.weight 128 65 [lg00GramCh_t11_1_0_0, lg00GramCh_t11_1_0_1,
        lg00GramCh_t11_1_0_2]) :=
  realPart_of_chunks lg00GramHd_t11_1_0 (ChunksOk.cons lg00GramCk_t11_1_0_0 (ChunksOk.cons
    lg00GramCk_t11_1_0_1 (ChunksOk.cons lg00GramCk_t11_1_0_2 ChunksOk.nil)))

theorem lg00GramCv_t11_1_1 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 1, 1] 1 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t11_1_1_0 :
    groupOk lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00GramPrt_t11_1_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_t11_1_2 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 1, 1] 2 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t11_1_2_0 :
    groupOk lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00GramPrt_t11_1_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_t11_1_3 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 1, 1] 3 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t11_1_3_0 :
    groupOk lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert

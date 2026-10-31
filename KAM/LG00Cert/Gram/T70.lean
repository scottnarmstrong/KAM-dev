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
public import KAM.LG00Cert.Gram.T69

/-!
# LG00 Gram stage, module 70 (generated)

Pieces: Ht10_0_0 (head), Rt10_0_0 (part), Cvt10_0_1 (decide), Gt10_0_1_0 (group), Rt10_0_1 (part),
  Cvt10_0_2 (decide), Gt10_0_2_0 (group), Rt10_0_2 (part), Cvt10_0_3 (decide), Gt10_0_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramHd_t10_0_0 :
    partHeadOk lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      0 128 66 0 (chunksLen [lg00GramCh_t10_0_0_0, lg00GramCh_t10_0_0_1, lg00GramCh_t10_0_0_2]) =
        true := by
  decide +kernel

theorem lg00GramPrt_t10_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      0 = some (chunksPart lg00Cert.weight 128 66 [lg00GramCh_t10_0_0_0, lg00GramCh_t10_0_0_1,
        lg00GramCh_t10_0_0_2]) :=
  realPart_of_chunks lg00GramHd_t10_0_0 (ChunksOk.cons lg00GramCk_t10_0_0_0 (ChunksOk.cons
    lg00GramCk_t10_0_0_1 (ChunksOk.cons lg00GramCk_t10_0_0_2 ChunksOk.nil)))

theorem lg00GramCv_t10_0_1 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t10_0_1_0 :
    groupOk lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00GramPrt_t10_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_t10_0_2 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 0, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t10_0_2_0 :
    groupOk lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00GramPrt_t10_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_t10_0_3 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 0, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t10_0_3_0 :
    groupOk lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert

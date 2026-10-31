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
public import KAM.LG00Cert.Gram.T57

/-!
# LG00 Gram stage, module 58 (generated)

Pieces: Ct00_0_0_2 (chunk), Ct00_0_0_3 (chunk), Ht00_0_0 (head), Rt00_0_0 (part), Cvt00_0_1
  (decide), Gt00_0_1_0 (group), Rt00_0_1 (part), Cvt00_0_2 (decide), Gt00_0_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramCk_t00_0_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 0, 0] 0 67 3000 lg00GramCh_t00_0_0_2 = true
    := by
  decide +kernel

theorem lg00GramCk_t00_0_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [3, 1, 0, 0, 0] 0 67 4500 lg00GramCh_t00_0_0_3 = true
    := by
  decide +kernel

theorem lg00GramHd_t00_0_0 :
    partHeadOk lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      0 128 67 0 (chunksLen [lg00GramCh_t00_0_0_0, lg00GramCh_t00_0_0_1, lg00GramCh_t00_0_0_2,
        lg00GramCh_t00_0_0_3]) = true := by
  decide +kernel

theorem lg00GramPrt_t00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      0 = some (chunksPart lg00Cert.weight 128 67 [lg00GramCh_t00_0_0_0, lg00GramCh_t00_0_0_1,
        lg00GramCh_t00_0_0_2, lg00GramCh_t00_0_0_3]) :=
  realPart_of_chunks lg00GramHd_t00_0_0 (ChunksOk.cons lg00GramCk_t00_0_0_0 (ChunksOk.cons
    lg00GramCk_t00_0_0_1 (ChunksOk.cons lg00GramCk_t00_0_0_2 (ChunksOk.cons lg00GramCk_t00_0_0_3
    ChunksOk.nil))))

theorem lg00GramCv_t00_0_1 :
    coverOk lg00Cert.cfgLow [3, 1, 0, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t00_0_1_0 :
    groupOk lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00GramPrt_t00_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_t00_0_2 :
    coverOk lg00Cert.cfgLow [3, 1, 0, 0, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t00_0_2_0 :
    groupOk lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert

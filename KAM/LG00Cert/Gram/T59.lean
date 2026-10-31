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
public import KAM.LG00Cert.Gram.T56
public import KAM.LG00Cert.Gram.T57
public import KAM.LG00Cert.Gram.T58

/-!
# LG00 Gram stage, module 59 (generated)

Pieces: Rt00_0_2 (part), Cvt00_0_3 (decide), Gt00_0_3_0 (group), Rt00_0_3 (part), Vt00_0 (decide),
  Mt00_0 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_t00_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_t00_0_3 :
    coverOk lg00Cert.cfgLow [3, 1, 0, 0, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_t00_0_3_0 :
    groupOk lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00GramPrt_t00_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00GramPv_t00_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 0, 0] (CertModel.mk 0 (gramInvPoly
      lg00Cert.gramInv 0 0) (CertArith.ofInt 0)) (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1],
      [lg00GramE_0_1, lg00GramE_1_1]] 0 0) ![(chunksPart lg00Cert.weight 128 67
      [lg00GramCh_t00_0_0_0, lg00GramCh_t00_0_0_1, lg00GramCh_t00_0_0_2, lg00GramCh_t00_0_0_3]),
      ([], 0), ([], 0), ([], 0)]).map fun x => x.segBeq lg00GramPm_t00_0) = some true := by
  decide +kernel

theorem lg00GramP_t00_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 0, 0]
      (CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 0) (CertArith.ofInt 0))
      (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0 0)
      = lg00GramPm_t00_0 :=
  mul_eq_of_parts
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 67 [lg00GramCh_t00_0_0_0, lg00GramCh_t00_0_0_1,
      lg00GramCh_t00_0_0_2, lg00GramCh_t00_0_0_3]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_t00_0_0 lg00GramCv_t00_0_1 lg00GramCv_t00_0_2 lg00GramCv_t00_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_t00_0_0_0 (AllP.cons lg00GramPg_t00_0_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00GramPg_t00_0_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_t00_0_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00GramPg_t00_0_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_t00_0_0 lg00GramPrt_t00_0_1 lg00GramPrt_t00_0_2 lg00GramPrt_t00_0_3)
    lg00GramPv_t00_0

end KAM.LG00Cert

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
public import KAM.LG00Cert.Gram.T68
public import KAM.LG00Cert.Gram.T69
public import KAM.LG00Cert.Gram.T70

/-!
# LG00 Gram stage, module 71 (generated)

Pieces: Rt10_0_3 (part), Vt10_0 (decide), Mt10_0 (product), Cvt10_1_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_t10_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 0, 0]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0
        0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00GramPv_t10_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 0, 0] (CertModel.mk 0 (gramInvPoly
      lg00Cert.gramInv 1 0) (CertArith.ofInt 0)) (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1],
      [lg00GramE_0_1, lg00GramE_1_1]] 0 0) ![(chunksPart lg00Cert.weight 128 66
      [lg00GramCh_t10_0_0_0, lg00GramCh_t10_0_0_1, lg00GramCh_t10_0_0_2]), ([], 0), ([], 0), ([],
      0)]).map fun x => x.segBeq lg00GramPm_t10_0) = some true := by
  decide +kernel

theorem lg00GramP_t10_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 0, 0]
      (CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 0) (CertArith.ofInt 0))
      (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 0 0)
      = lg00GramPm_t10_0 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 66 [lg00GramCh_t10_0_0_0, lg00GramCh_t10_0_0_1,
      lg00GramCh_t10_0_0_2]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_t10_0_0 lg00GramCv_t10_0_1 lg00GramCv_t10_0_2 lg00GramCv_t10_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_t10_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_t10_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00GramPg_t10_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00GramPg_t10_0_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_t10_0_0 lg00GramPrt_t10_0_1 lg00GramPrt_t10_0_2 lg00GramPrt_t10_0_3)
    lg00GramPv_t10_0

theorem lg00GramCv_t10_1_0 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 0, 1] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

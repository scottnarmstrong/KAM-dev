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
public import KAM.LG00Cert.Gram.T65
public import KAM.LG00Cert.Gram.T66
public import KAM.LG00Cert.Gram.T67
public import KAM.LG00Cert.Kernel.GramTwo

/-!
# LG00 Gram stage, module 68 (generated)

Pieces: Rt01_1_3 (part), Vt01_1 (decide), Mt01_1 (product), GT0_1 (entry), Cvt10_0_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_t01_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00GramPv_t01_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 1, 1] (CertModel.mk 0 (gramInvPoly
      lg00Cert.gramInv 0 1) (CertArith.ofInt 0)) (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1],
      [lg00GramE_0_1, lg00GramE_1_1]] 1 1) ![(chunksPart lg00Cert.weight 128 66
      [lg00GramCh_t01_1_0_0, lg00GramCh_t01_1_0_1, lg00GramCh_t01_1_0_2]), ([], 0), ([], 0), ([],
      0)]).map fun x => x.segBeq lg00GramPm_t01_1) = some true := by
  decide +kernel

theorem lg00GramP_t01_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 1, 0, 1, 1]
      (CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 0 1) (CertArith.ofInt 0))
      (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1 1)
      = lg00GramPm_t01_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 66 [lg00GramCh_t01_1_0_0, lg00GramCh_t01_1_0_1,
      lg00GramCh_t01_1_0_2]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_t01_1_0 lg00GramCv_t01_1_1 lg00GramCv_t01_1_2 lg00GramCv_t01_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_t01_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_t01_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00GramPg_t01_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00GramPg_t01_1_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_t01_1_0 lg00GramPrt_t01_1_1 lg00GramPrt_t01_1_2 lg00GramPrt_t01_1_3)
    lg00GramPv_t01_1

theorem lg00GramTq_0_1 :
    gramBGModel 2 lg00Cert.gramInv
      [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]]
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc 0 1 = lg00GramT_0_1 :=
  gramBGModel_two_eq lg00GramP_t01_0 lg00GramP_t01_1
    (by decide +kernel)

theorem lg00GramCv_t10_0_0 :
    coverOk lg00Cert.cfgLow [3, 1, 1, 0, 0] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

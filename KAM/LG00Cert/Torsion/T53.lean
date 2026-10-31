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
public import KAM.LG00Cert.Torsion.D0
public import KAM.LG00Cert.Torsion.D1
public import KAM.LG00Cert.Torsion.T50
public import KAM.LG00Cert.Torsion.T51
public import KAM.LG00Cert.Torsion.T52

/-!
# LG00 Torsion stage, module 53 (generated)

Pieces: Vs0_30_1 (decide), Ms0_30_1 (product), Cvs0_31_0_0 (decide), Gs0_31_0_0_0 (group),
  Rs0_31_0_0 (part), Cvs0_31_0_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s0_30_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 0, 3, 0, 1] (modelMatrixEntry (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1) (modelMatrixEntry (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 1 0) ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128
      77 [lg00TorsionCh_s0_30_1_3_0, lg00TorsionCh_s0_30_1_3_1, lg00TorsionCh_s0_30_1_3_2,
      lg00TorsionCh_s0_30_1_3_3, lg00TorsionCh_s0_30_1_3_4])]).map fun x => x.segBeq
      lg00TorsionPm_s0_30_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s0_30_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 0, 3, 0, 1]
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1)
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0)
      = lg00TorsionPm_s0_30_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 77
      [lg00TorsionCh_s0_30_1_3_0, lg00TorsionCh_s0_30_1_3_1, lg00TorsionCh_s0_30_1_3_2,
      lg00TorsionCh_s0_30_1_3_3, lg00TorsionCh_s0_30_1_3_4])])
    (forall_fin4 lg00TorsionCv_s0_30_1_0 lg00TorsionCv_s0_30_1_1 lg00TorsionCv_s0_30_1_2
      lg00TorsionCv_s0_30_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s0_30_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s0_30_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s0_30_1_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s0_30_1_3_0 (AllP.cons
      lg00TorsionPg_s0_30_1_3_1 AllP.nil))))
    (forall_fin4 lg00TorsionPrt_s0_30_1_0 lg00TorsionPrt_s0_30_1_1 lg00TorsionPrt_s0_30_1_2
      lg00TorsionPrt_s0_30_1_3)
    lg00TorsionPv_s0_30_1

theorem lg00TorsionCv_s0_31_0_0 :
    coverOk lg00Cert.cfgLow [4, 0, 3, 1, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_31_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 0, 3, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_31_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 3, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_31_0_1 :
    coverOk lg00Cert.cfgLow [4, 0, 3, 1, 0] 1 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

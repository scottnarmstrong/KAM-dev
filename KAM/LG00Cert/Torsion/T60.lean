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
public import KAM.LG00Cert.Kernel.StageTwo
public import KAM.LG00Cert.Torsion.D0
public import KAM.LG00Cert.Torsion.D1
public import KAM.LG00Cert.Torsion.T11
public import KAM.LG00Cert.Torsion.T15
public import KAM.LG00Cert.Torsion.T19
public import KAM.LG00Cert.Torsion.T23
public import KAM.LG00Cert.Torsion.T27
public import KAM.LG00Cert.Torsion.T3
public import KAM.LG00Cert.Torsion.T31
public import KAM.LG00Cert.Torsion.T35
public import KAM.LG00Cert.Torsion.T38
public import KAM.LG00Cert.Torsion.T42
public import KAM.LG00Cert.Torsion.T45
public import KAM.LG00Cert.Torsion.T49
public import KAM.LG00Cert.Torsion.T53
public import KAM.LG00Cert.Torsion.T56
public import KAM.LG00Cert.Torsion.T57
public import KAM.LG00Cert.Torsion.T58
public import KAM.LG00Cert.Torsion.T59
public import KAM.LG00Cert.Torsion.T7

/-!
# LG00 Torsion stage, module 60 (generated)

Pieces: Ms0_31_1 (product), E0_0_0 (entry), E0_0_1 (entry), E0_1_0 (entry), E0_1_1 (entry), E0_2_0
  (entry), E0_2_1 (entry), E0_3_0 (entry), E0_3_1 (entry), S0 (stage), Cvs1_00_0_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionP_s0_31_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 0, 3, 1, 1]
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1)
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1)
      = lg00TorsionPm_s0_31_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 76
      [lg00TorsionCh_s0_31_1_3_0, lg00TorsionCh_s0_31_1_3_1, lg00TorsionCh_s0_31_1_3_2,
      lg00TorsionCh_s0_31_1_3_3])])
    (forall_fin4 lg00TorsionCv_s0_31_1_0 lg00TorsionCv_s0_31_1_1 lg00TorsionCv_s0_31_1_2
      lg00TorsionCv_s0_31_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s0_31_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s0_31_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s0_31_1_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s0_31_1_3_0 (AllP.cons
      lg00TorsionPg_s0_31_1_3_1 AllP.nil))))
    (forall_fin4 lg00TorsionPrt_s0_31_1_0 lg00TorsionPrt_s0_31_1_1 lg00TorsionPrt_s0_31_1_2
      lg00TorsionPrt_s0_31_1_3)
    lg00TorsionPv_s0_31_1

theorem lg00TE_0_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0 =
      modelMatrixEntry lg00TS0 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_00_0, lg00TorsionPm_s0_00_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_00_0 lg00TorsionP_s0_00_1)
    (by decide +kernel)

theorem lg00TE_0_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1 =
      modelMatrixEntry lg00TS0 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_01_0, lg00TorsionPm_s0_01_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_01_0 lg00TorsionP_s0_01_1)
    (by decide +kernel)

theorem lg00TE_0_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0 =
      modelMatrixEntry lg00TS0 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_10_0, lg00TorsionPm_s0_10_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_10_0 lg00TorsionP_s0_10_1)
    (by decide +kernel)

theorem lg00TE_0_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1 =
      modelMatrixEntry lg00TS0 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_11_0, lg00TorsionPm_s0_11_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_11_0 lg00TorsionP_s0_11_1)
    (by decide +kernel)

theorem lg00TE_0_2_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 2 0 =
      modelMatrixEntry lg00TS0 2 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_20_0, lg00TorsionPm_s0_20_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_20_0 lg00TorsionP_s0_20_1)
    (by decide +kernel)

theorem lg00TE_0_2_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 2 1 =
      modelMatrixEntry lg00TS0 2 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_21_0, lg00TorsionPm_s0_21_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_21_0 lg00TorsionP_s0_21_1)
    (by decide +kernel)

theorem lg00TE_0_3_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 3 0 =
      modelMatrixEntry lg00TS0 3 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_30_0, lg00TorsionPm_s0_30_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_30_0 lg00TorsionP_s0_30_1)
    (by decide +kernel)

theorem lg00TE_0_3_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) 3 1 =
      modelMatrixEntry lg00TS0 3 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s0_31_0, lg00TorsionPm_s0_31_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s0_31_0 lg00TorsionP_s0_31_1)
    (by decide +kernel)

theorem lg00TStage_0 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 0] (2 + 2) 2 2 (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) =
      lg00TS0 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_four (forall_lt_two lg00TE_0_0_0 lg00TE_0_0_1) (forall_lt_two lg00TE_0_1_0
      lg00TE_0_1_1) (forall_lt_two lg00TE_0_2_0 lg00TE_0_2_1) (forall_lt_two lg00TE_0_3_0
      lg00TE_0_3_1))

theorem lg00TorsionCv_s1_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 1, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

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
public import KAM.LG00Cert.Torsion.D10
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.D9
public import KAM.LG00Cert.Torsion.T316
public import KAM.LG00Cert.Torsion.T320
public import KAM.LG00Cert.Torsion.T324
public import KAM.LG00Cert.Torsion.T328
public import KAM.LG00Cert.Torsion.T332
public import KAM.LG00Cert.Torsion.T336
public import KAM.LG00Cert.Torsion.T340
public import KAM.LG00Cert.Torsion.T344
public import KAM.LG00Cert.Torsion.T348
public import KAM.LG00Cert.Torsion.T352
public import KAM.LG00Cert.Torsion.T356
public import KAM.LG00Cert.Torsion.T360

/-!
# LG00 Torsion stage, module 361 (generated)

Pieces: E6_1_0 (entry), E6_1_1 (entry), E6_2_0 (entry), E6_2_1 (entry), E6_3_0 (entry), E6_3_1
  (entry), S6 (stage), Cvs7_00_0_0 (decide), Gs7_00_0_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TE_6_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 1 0 = modelMatrixEntry lg00TS6 1 0
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_10_0, lg00TorsionPm_s6_10_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_10_0 lg00TorsionP_s6_10_1)
    (by decide +kernel)

theorem lg00TE_6_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 1 1 = modelMatrixEntry lg00TS6 1 1
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_11_0, lg00TorsionPm_s6_11_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_11_0 lg00TorsionP_s6_11_1)
    (by decide +kernel)

theorem lg00TE_6_2_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 2 0 = modelMatrixEntry lg00TS6 2 0
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_20_0, lg00TorsionPm_s6_20_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_20_0 lg00TorsionP_s6_20_1)
    (by decide +kernel)

theorem lg00TE_6_2_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 2 1 = modelMatrixEntry lg00TS6 2 1
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_21_0, lg00TorsionPm_s6_21_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_21_0 lg00TorsionP_s6_21_1)
    (by decide +kernel)

theorem lg00TE_6_3_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 3 0 = modelMatrixEntry lg00TS6 3 0
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_30_0, lg00TorsionPm_s6_30_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_30_0 lg00TorsionP_s6_30_1)
    (by decide +kernel)

theorem lg00TE_6_3_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 3 1 = modelMatrixEntry lg00TS6 3 1
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_31_0, lg00TorsionPm_s6_31_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_31_0 lg00TorsionP_s6_31_1)
    (by decide +kernel)

theorem lg00TStage_6 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] (2 + 2) 2 2 (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) = lg00TS6 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_four (forall_lt_two lg00TE_6_0_0 lg00TE_6_0_1) (forall_lt_two lg00TE_6_1_0
      lg00TE_6_1_1) (forall_lt_two lg00TE_6_2_0 lg00TE_6_2_1) (forall_lt_two lg00TE_6_3_0
      lg00TE_6_3_1))

theorem lg00TorsionCv_s7_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 7, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 7, 0, 0, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert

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
public import KAM.LG00Cert.Torsion.D12
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T425
public import KAM.LG00Cert.Torsion.T428
public import KAM.LG00Cert.Torsion.T432
public import KAM.LG00Cert.Torsion.T435
public import KAM.LG00Cert.Torsion.T438
public import KAM.LG00Cert.Torsion.T441
public import KAM.LG00Cert.Torsion.T445
public import KAM.LG00Cert.Torsion.T448
public import KAM.LG00Cert.Torsion.T451
public import KAM.LG00Cert.Torsion.T454
public import KAM.LG00Cert.Torsion.T457
public import KAM.LG00Cert.Torsion.T461
public import KAM.LG00Cert.Torsion.T464
public import KAM.LG00Cert.Torsion.T467
public import KAM.LG00Cert.Torsion.T470
public import KAM.LG00Cert.Torsion.T474

/-!
# LG00 Torsion stage, module 475 (generated)

Pieces: E7_2_0 (entry), E7_2_1 (entry), E7_3_0 (entry), E7_3_1 (entry), S7 (stage), Cvs8_00_0_0
  (decide), Gs8_00_0_0_0 (group), Rs8_00_0_0 (part), Cvs8_00_0_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TE_7_2_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 2 0 = modelMatrixEntry lg00TS7 2 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_20_0, lg00TorsionPm_s7_20_1,
    lg00TorsionPm_s7_20_2, lg00TorsionPm_s7_20_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_20_0 lg00TorsionP_s7_20_1 lg00TorsionP_s7_20_2
      lg00TorsionP_s7_20_3)
    (by decide +kernel)

theorem lg00TE_7_2_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 2 1 = modelMatrixEntry lg00TS7 2 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_21_0, lg00TorsionPm_s7_21_1,
    lg00TorsionPm_s7_21_2, lg00TorsionPm_s7_21_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_21_0 lg00TorsionP_s7_21_1 lg00TorsionP_s7_21_2
      lg00TorsionP_s7_21_3)
    (by decide +kernel)

theorem lg00TE_7_3_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 3 0 = modelMatrixEntry lg00TS7 3 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_30_0, lg00TorsionPm_s7_30_1,
    lg00TorsionPm_s7_30_2, lg00TorsionPm_s7_30_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_30_0 lg00TorsionP_s7_30_1 lg00TorsionP_s7_30_2
      lg00TorsionP_s7_30_3)
    (by decide +kernel)

theorem lg00TE_7_3_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 3 1 = modelMatrixEntry lg00TS7 3 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_31_0, lg00TorsionPm_s7_31_1,
    lg00TorsionPm_s7_31_2, lg00TorsionPm_s7_31_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_31_0 lg00TorsionP_s7_31_1 lg00TorsionP_s7_31_2
      lg00TorsionP_s7_31_3)
    (by decide +kernel)

theorem lg00TStage_7 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (2 + 2) 2 (dxhModels
      2 lg00TMs) (modelMatOmega 2 2 lg00TS0) = lg00TS7 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_four (forall_lt_two lg00TE_7_0_0 lg00TE_7_0_1) (forall_lt_two lg00TE_7_1_0
      lg00TE_7_1_1) (forall_lt_two lg00TE_7_2_0 lg00TE_7_2_1) (forall_lt_two lg00TE_7_3_0
      lg00TE_7_3_1))

theorem lg00TorsionCv_s8_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 8, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s8_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 8, 0, 0, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s8_00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 8, 0, 0, 0]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s8_00_0_1 :
    coverOk lg00Cert.cfgLow [4, 8, 0, 0, 0] 1 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert

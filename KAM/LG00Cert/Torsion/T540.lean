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
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D14
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T511
public import KAM.LG00Cert.Torsion.T515
public import KAM.LG00Cert.Torsion.T519
public import KAM.LG00Cert.Torsion.T523
public import KAM.LG00Cert.Torsion.T527
public import KAM.LG00Cert.Torsion.T531
public import KAM.LG00Cert.Torsion.T535
public import KAM.LG00Cert.Torsion.T539

/-!
# LG00 Torsion stage, module 540 (generated)

Pieces: E8_1_0 (entry), E8_1_1 (entry), S8 (stage), Cvs9_00_0_0 (decide), Gs9_00_0_0_0 (group),
  Rs9_00_0_0 (part), Cvs9_00_0_1 (decide), Gs9_00_0_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TE_8_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 8] (2 + 2) (modelMatTranspose (2
      + 2) 2 (modelMatOmega 2 2 lg00TS0)) (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
      lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 0 = modelMatrixEntry lg00TS8
      1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s8_10_0, lg00TorsionPm_s8_10_1,
    lg00TorsionPm_s8_10_2, lg00TorsionPm_s8_10_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s8_10_0 lg00TorsionP_s8_10_1 lg00TorsionP_s8_10_2
      lg00TorsionP_s8_10_3)
    (by decide +kernel)

theorem lg00TE_8_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 8] (2 + 2) (modelMatTranspose (2
      + 2) 2 (modelMatOmega 2 2 lg00TS0)) (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
      lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1 = modelMatrixEntry lg00TS8
      1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s8_11_0, lg00TorsionPm_s8_11_1,
    lg00TorsionPm_s8_11_2, lg00TorsionPm_s8_11_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s8_11_0 lg00TorsionP_s8_11_1 lg00TorsionP_s8_11_2
      lg00TorsionP_s8_11_3)
    (by decide +kernel)

theorem lg00TStage_8 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 8] 2 (2 + 2) 2
      (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2
      (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) = lg00TS8 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_two (forall_lt_two lg00TE_8_0_0 lg00TE_8_0_1) (forall_lt_two lg00TE_8_1_0
      lg00TE_8_1_1))

theorem lg00TorsionCv_s9_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 0, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 0, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s9_00_0_1 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 0, 0] 1 [[0], [1]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_00_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 0, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert

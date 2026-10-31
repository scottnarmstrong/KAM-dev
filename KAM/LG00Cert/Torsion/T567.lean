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
public import KAM.LG00Cert.Torsion.D15
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T542
public import KAM.LG00Cert.Torsion.T545
public import KAM.LG00Cert.Torsion.T549
public import KAM.LG00Cert.Torsion.T553
public import KAM.LG00Cert.Torsion.T556
public import KAM.LG00Cert.Torsion.T559
public import KAM.LG00Cert.Torsion.T563
public import KAM.LG00Cert.Torsion.T564
public import KAM.LG00Cert.Torsion.T565
public import KAM.LG00Cert.Torsion.T566

/-!
# LG00 Torsion stage, module 567 (generated)

Pieces: Gs9_01_3_3_0 (group), Rs9_01_3_3 (part), Vs9_01_3 (decide), Ms9_01_3 (product), E9_0_0
  (entry), E9_0_1 (entry).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s9_01_3_3_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 1, 3]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_01_3_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 3]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s9_01_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 3] (modelMatrixEntry (d1Models 2
      lg00TMs) 0 3) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 1) ![(chunksPart
      lg00Cert.weight 128 76 [lg00TorsionCh_s9_01_3_0_0, lg00TorsionCh_s9_01_3_0_1,
      lg00TorsionCh_s9_01_3_0_2, lg00TorsionCh_s9_01_3_0_3]), ([], 0), ([], 0), ([], 0)]).map fun x
      => x.segBeq lg00TorsionPm_s9_01_3) = some true := by
  decide +kernel

theorem lg00TorsionP_s9_01_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 3]
      (modelMatrixEntry (d1Models 2 lg00TMs) 0 3)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 1)
      = lg00TorsionPm_s9_01_3 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 76 [lg00TorsionCh_s9_01_3_0_0,
      lg00TorsionCh_s9_01_3_0_1, lg00TorsionCh_s9_01_3_0_2, lg00TorsionCh_s9_01_3_0_3]), ([], 0),
      ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s9_01_3_0 lg00TorsionCv_s9_01_3_1 lg00TorsionCv_s9_01_3_2
      lg00TorsionCv_s9_01_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s9_01_3_0_0 (AllP.cons
      lg00TorsionPg_s9_01_3_0_1 (AllP.cons lg00TorsionPg_s9_01_3_0_2 AllP.nil)))) (AllP.mem
      (AllP.cons lg00TorsionPg_s9_01_3_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s9_01_3_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s9_01_3_3_0
      AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s9_01_3_0 lg00TorsionPrt_s9_01_3_1 lg00TorsionPrt_s9_01_3_2
      lg00TorsionPrt_s9_01_3_3)
    lg00TorsionPv_s9_01_3

theorem lg00TE_9_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 9] (2 + 2) (d1Models 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 0 0 = modelMatrixEntry lg00TS9 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s9_00_0, lg00TorsionPm_s9_00_1,
    lg00TorsionPm_s9_00_2, lg00TorsionPm_s9_00_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s9_00_0 lg00TorsionP_s9_00_1 lg00TorsionP_s9_00_2
      lg00TorsionP_s9_00_3)
    (by decide +kernel)

theorem lg00TE_9_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 9] (2 + 2) (d1Models 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 0 1 = modelMatrixEntry lg00TS9 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s9_01_0, lg00TorsionPm_s9_01_1,
    lg00TorsionPm_s9_01_2, lg00TorsionPm_s9_01_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s9_01_0 lg00TorsionP_s9_01_1 lg00TorsionP_s9_01_2
      lg00TorsionP_s9_01_3)
    (by decide +kernel)

end KAM.LG00Cert

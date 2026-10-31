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
public import KAM.LG00Cert.Torsion.D11
public import KAM.LG00Cert.Torsion.D12
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T365
public import KAM.LG00Cert.Torsion.T368
public import KAM.LG00Cert.Torsion.T373
public import KAM.LG00Cert.Torsion.T377
public import KAM.LG00Cert.Torsion.T381
public import KAM.LG00Cert.Torsion.T384
public import KAM.LG00Cert.Torsion.T388
public import KAM.LG00Cert.Torsion.T392
public import KAM.LG00Cert.Torsion.T395
public import KAM.LG00Cert.Torsion.T399
public import KAM.LG00Cert.Torsion.T403
public import KAM.LG00Cert.Torsion.T407
public import KAM.LG00Cert.Torsion.T410
public import KAM.LG00Cert.Torsion.T414
public import KAM.LG00Cert.Torsion.T418
public import KAM.LG00Cert.Torsion.T422
public import KAM.LG00Cert.Torsion.T470
public import KAM.LG00Cert.Torsion.T471
public import KAM.LG00Cert.Torsion.T472
public import KAM.LG00Cert.Torsion.T473

/-!
# LG00 Torsion stage, module 474 (generated)

Pieces: Vs7_31_3 (decide), Ms7_31_3 (product), E7_0_0 (entry), E7_0_1 (entry), E7_1_0 (entry),
  E7_1_1 (entry).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s7_31_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 7, 3, 1, 3] (modelMatrixEntry (dxhModels 2
      lg00TMs) 3 3) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 1) ![([], 0), ([], 0), ([], 0),
      (chunksPart lg00Cert.weight 128 78 [lg00TorsionCh_s7_31_3_3_0, lg00TorsionCh_s7_31_3_3_1,
      lg00TorsionCh_s7_31_3_3_2, lg00TorsionCh_s7_31_3_3_3, lg00TorsionCh_s7_31_3_3_4])]).map fun x
      => x.segBeq lg00TorsionPm_s7_31_3) = some true := by
  decide +kernel

theorem lg00TorsionP_s7_31_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 7, 3, 1, 3]
      (modelMatrixEntry (dxhModels 2 lg00TMs) 3 3)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 1)
      = lg00TorsionPm_s7_31_3 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 78
      [lg00TorsionCh_s7_31_3_3_0, lg00TorsionCh_s7_31_3_3_1, lg00TorsionCh_s7_31_3_3_2,
      lg00TorsionCh_s7_31_3_3_3, lg00TorsionCh_s7_31_3_3_4])])
    (forall_fin4 lg00TorsionCv_s7_31_3_0 lg00TorsionCv_s7_31_3_1 lg00TorsionCv_s7_31_3_2
      lg00TorsionCv_s7_31_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s7_31_3_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s7_31_3_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s7_31_3_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s7_31_3_3_0 (AllP.cons
      lg00TorsionPg_s7_31_3_3_1 (AllP.cons lg00TorsionPg_s7_31_3_3_2 AllP.nil)))))
    (forall_fin4 lg00TorsionPrt_s7_31_3_0 lg00TorsionPrt_s7_31_3_1 lg00TorsionPrt_s7_31_3_2
      lg00TorsionPrt_s7_31_3_3)
    lg00TorsionPv_s7_31_3

theorem lg00TE_7_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 0 0 = modelMatrixEntry lg00TS7 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_00_0, lg00TorsionPm_s7_00_1,
    lg00TorsionPm_s7_00_2, lg00TorsionPm_s7_00_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_00_0 lg00TorsionP_s7_00_1 lg00TorsionP_s7_00_2
      lg00TorsionP_s7_00_3)
    (by decide +kernel)

theorem lg00TE_7_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 0 1 = modelMatrixEntry lg00TS7 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_01_0, lg00TorsionPm_s7_01_1,
    lg00TorsionPm_s7_01_2, lg00TorsionPm_s7_01_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_01_0 lg00TorsionP_s7_01_1 lg00TorsionP_s7_01_2
      lg00TorsionP_s7_01_3)
    (by decide +kernel)

theorem lg00TE_7_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 1 0 = modelMatrixEntry lg00TS7 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_10_0, lg00TorsionPm_s7_10_1,
    lg00TorsionPm_s7_10_2, lg00TorsionPm_s7_10_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_10_0 lg00TorsionP_s7_10_1 lg00TorsionP_s7_10_2
      lg00TorsionP_s7_10_3)
    (by decide +kernel)

theorem lg00TE_7_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 7] (2 + 2) (dxhModels 2 lg00TMs)
      (modelMatOmega 2 2 lg00TS0) 1 1 = modelMatrixEntry lg00TS7 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s7_11_0, lg00TorsionPm_s7_11_1,
    lg00TorsionPm_s7_11_2, lg00TorsionPm_s7_11_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s7_11_0 lg00TorsionP_s7_11_1 lg00TorsionP_s7_11_2
      lg00TorsionP_s7_11_3)
    (by decide +kernel)

end KAM.LG00Cert

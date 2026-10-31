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
public import KAM.LG00Cert.Torsion.D10
public import KAM.LG00Cert.Torsion.D11
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T373
public import KAM.LG00Cert.Torsion.T374
public import KAM.LG00Cert.Torsion.T375
public import KAM.LG00Cert.Torsion.T376

/-!
# LG00 Torsion stage, module 377 (generated)

Pieces: Rs7_00_3_2 (part), Cvs7_00_3_3 (decide), Gs7_00_3_3_0 (group), Rs7_00_3_3 (part), Vs7_00_3
  (decide), Ms7_00_3 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s7_00_3_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s7_00_3_3 :
    coverOk lg00Cert.cfgLow [4, 7, 0, 0, 3] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_00_3_3_0 :
    groupOk lg00Cert.cfgLow [4, 7, 0, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_00_3_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 3]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s7_00_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 3] (modelMatrixEntry (dxhModels 2
      lg00TMs) 0 3) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0) ![(chunksPart
      lg00Cert.weight 128 82 [lg00TorsionCh_s7_00_3_0_0, lg00TorsionCh_s7_00_3_0_1,
      lg00TorsionCh_s7_00_3_0_2, lg00TorsionCh_s7_00_3_0_3, lg00TorsionCh_s7_00_3_0_4]), ([], 0),
      ([], 0), ([], 0)]).map fun x => x.segBeq lg00TorsionPm_s7_00_3) = some true := by
  decide +kernel

theorem lg00TorsionP_s7_00_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 3]
      (modelMatrixEntry (dxhModels 2 lg00TMs) 0 3)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 3 0)
      = lg00TorsionPm_s7_00_3 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 82 [lg00TorsionCh_s7_00_3_0_0,
      lg00TorsionCh_s7_00_3_0_1, lg00TorsionCh_s7_00_3_0_2, lg00TorsionCh_s7_00_3_0_3,
      lg00TorsionCh_s7_00_3_0_4]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s7_00_3_0 lg00TorsionCv_s7_00_3_1 lg00TorsionCv_s7_00_3_2
      lg00TorsionCv_s7_00_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s7_00_3_0_0 (AllP.cons
      lg00TorsionPg_s7_00_3_0_1 (AllP.cons lg00TorsionPg_s7_00_3_0_2 AllP.nil)))) (AllP.mem
      (AllP.cons lg00TorsionPg_s7_00_3_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s7_00_3_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s7_00_3_3_0
      AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s7_00_3_0 lg00TorsionPrt_s7_00_3_1 lg00TorsionPrt_s7_00_3_2
      lg00TorsionPrt_s7_00_3_3)
    lg00TorsionPv_s7_00_3

end KAM.LG00Cert

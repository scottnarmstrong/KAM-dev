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
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T361
public import KAM.LG00Cert.Torsion.T362
public import KAM.LG00Cert.Torsion.T363
public import KAM.LG00Cert.Torsion.T364

/-!
# LG00 Torsion stage, module 365 (generated)

Pieces: Rs7_00_0_3 (part), Vs7_00_0 (decide), Ms7_00_0 (product), Cvs7_00_1_0 (decide),
  Gs7_00_1_0_0 (group), Rs7_00_1_0 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s7_00_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 0]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s7_00_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 0] (modelMatrixEntry (dxhModels 2
      lg00TMs) 0 0) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0) ![([], 0), (chunksPart
      lg00Cert.weight 128 78 [lg00TorsionCh_s7_00_0_1_0, lg00TorsionCh_s7_00_0_1_1,
      lg00TorsionCh_s7_00_0_1_2, lg00TorsionCh_s7_00_0_1_3, lg00TorsionCh_s7_00_0_1_4]), ([], 0),
      ([], 0)]).map fun x => x.segBeq lg00TorsionPm_s7_00_0) = some true := by
  decide +kernel

theorem lg00TorsionP_s7_00_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 0]
      (modelMatrixEntry (dxhModels 2 lg00TMs) 0 0)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0)
      = lg00TorsionPm_s7_00_0 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1], [2]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 78 [lg00TorsionCh_s7_00_0_1_0,
      lg00TorsionCh_s7_00_0_1_1, lg00TorsionCh_s7_00_0_1_2, lg00TorsionCh_s7_00_0_1_3,
      lg00TorsionCh_s7_00_0_1_4]), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s7_00_0_0 lg00TorsionCv_s7_00_0_1 lg00TorsionCv_s7_00_0_2
      lg00TorsionCv_s7_00_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s7_00_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s7_00_0_1_0 (AllP.cons lg00TorsionPg_s7_00_0_1_1 (AllP.cons
      lg00TorsionPg_s7_00_0_1_2 AllP.nil)))) (AllP.mem (AllP.cons lg00TorsionPg_s7_00_0_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s7_00_0_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s7_00_0_0 lg00TorsionPrt_s7_00_0_1 lg00TorsionPrt_s7_00_0_2
      lg00TorsionPrt_s7_00_0_3)
    lg00TorsionPv_s7_00_0

theorem lg00TorsionCv_s7_00_1_0 :
    coverOk lg00Cert.cfgLow [4, 7, 0, 0, 1] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_00_1_0_0 :
    groupOk lg00Cert.cfgLow [4, 7, 0, 0, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_00_1_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 0, 0, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      0 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

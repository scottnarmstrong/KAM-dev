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
public import KAM.LG00Cert.Torsion.D12
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T425
public import KAM.LG00Cert.Torsion.T426
public import KAM.LG00Cert.Torsion.T427

/-!
# LG00 Torsion stage, module 428 (generated)

Pieces: Rs7_20_1_3 (part), Vs7_20_1 (decide), Ms7_20_1 (product), Cvs7_20_2_0 (decide),
  Gs7_20_2_0_0 (group), Rs7_20_2_0 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s7_20_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 2, 0, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s7_20_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 7, 2, 0, 1] (modelMatrixEntry (dxhModels 2
      lg00TMs) 2 1) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0) ![([], 0), ([], 0),
      (chunksPart lg00Cert.weight 128 49 [lg00TorsionCh_s7_20_1_2_0, lg00TorsionCh_s7_20_1_2_1]),
      ([], 0)]).map fun x => x.segBeq lg00TorsionPm_s7_20_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s7_20_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 7, 2, 0, 1]
      (modelMatrixEntry (dxhModels 2 lg00TMs) 2 1)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 0)
      = lg00TorsionPm_s7_20_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 49 [lg00TorsionCh_s7_20_1_2_0,
      lg00TorsionCh_s7_20_1_2_1]), ([], 0)])
    (forall_fin4 lg00TorsionCv_s7_20_1_0 lg00TorsionCv_s7_20_1_1 lg00TorsionCv_s7_20_1_2
      lg00TorsionCv_s7_20_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s7_20_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s7_20_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s7_20_1_2_0
      (AllP.cons lg00TorsionPg_s7_20_1_2_1 AllP.nil))) (AllP.mem (AllP.cons
      lg00TorsionPg_s7_20_1_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s7_20_1_0 lg00TorsionPrt_s7_20_1_1 lg00TorsionPrt_s7_20_1_2
      lg00TorsionPrt_s7_20_1_3)
    lg00TorsionPv_s7_20_1

theorem lg00TorsionCv_s7_20_2_0 :
    coverOk lg00Cert.cfgLow [4, 7, 2, 0, 2] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s7_20_2_0_0 :
    groupOk lg00Cert.cfgLow [4, 7, 2, 0, 2]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_20_2_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 2, 0, 2]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 2 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 0).poly)
      0 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

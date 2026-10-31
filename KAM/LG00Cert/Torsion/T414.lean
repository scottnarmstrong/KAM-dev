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
public import KAM.LG00Cert.Torsion.D12
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T411
public import KAM.LG00Cert.Torsion.T412
public import KAM.LG00Cert.Torsion.T413

/-!
# LG00 Torsion stage, module 414 (generated)

Pieces: Gs7_11_1_3_0 (group), Rs7_11_1_3 (part), Vs7_11_1 (decide), Ms7_11_1 (product), Cvs7_11_2_0
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s7_11_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 7, 1, 1, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s7_11_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 7, 1, 1, 1]
      ((modelMatrixEntry (dxhModels 2 lg00TMs) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s7_11_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 7, 1, 1, 1] (modelMatrixEntry (dxhModels 2
      lg00TMs) 1 1) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1) ![([], 0), (chunksPart
      lg00Cert.weight 128 77 [lg00TorsionCh_s7_11_1_1_0, lg00TorsionCh_s7_11_1_1_1,
      lg00TorsionCh_s7_11_1_1_2, lg00TorsionCh_s7_11_1_1_3]), ([], 0), ([], 0)]).map fun x =>
      x.segBeq lg00TorsionPm_s7_11_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s7_11_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 7, 1, 1, 1]
      (modelMatrixEntry (dxhModels 2 lg00TMs) 1 1)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1)
      = lg00TorsionPm_s7_11_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1], [2]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 77 [lg00TorsionCh_s7_11_1_1_0,
      lg00TorsionCh_s7_11_1_1_1, lg00TorsionCh_s7_11_1_1_2, lg00TorsionCh_s7_11_1_1_3]), ([], 0),
      ([], 0)])
    (forall_fin4 lg00TorsionCv_s7_11_1_0 lg00TorsionCv_s7_11_1_1 lg00TorsionCv_s7_11_1_2
      lg00TorsionCv_s7_11_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s7_11_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s7_11_1_1_0 (AllP.cons lg00TorsionPg_s7_11_1_1_1 (AllP.cons
      lg00TorsionPg_s7_11_1_1_2 AllP.nil)))) (AllP.mem (AllP.cons lg00TorsionPg_s7_11_1_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s7_11_1_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s7_11_1_0 lg00TorsionPrt_s7_11_1_1 lg00TorsionPrt_s7_11_1_2
      lg00TorsionPrt_s7_11_1_3)
    lg00TorsionPv_s7_11_1

theorem lg00TorsionCv_s7_11_2_0 :
    coverOk lg00Cert.cfgLow [4, 7, 1, 1, 2] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert

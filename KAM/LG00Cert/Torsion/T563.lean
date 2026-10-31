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
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D14
public import KAM.LG00Cert.Torsion.D15
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T559
public import KAM.LG00Cert.Torsion.T560
public import KAM.LG00Cert.Torsion.T561
public import KAM.LG00Cert.Torsion.T562

/-!
# LG00 Torsion stage, module 563 (generated)

Pieces: Rs9_01_2_2 (part), Cvs9_01_2_3 (decide), Gs9_01_2_3_0 (group), Rs9_01_2_3 (part), Vs9_01_2
  (decide), Ms9_01_2 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s9_01_2_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 2]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s9_01_2_3 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 1, 2] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_01_2_3_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 1, 2]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_01_2_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 2]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s9_01_2 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 2] (modelMatrixEntry (d1Models 2
      lg00TMs) 0 2) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1) ![(chunksPart
      lg00Cert.weight 128 78 [lg00TorsionCh_s9_01_2_0_0, lg00TorsionCh_s9_01_2_0_1,
      lg00TorsionCh_s9_01_2_0_2, lg00TorsionCh_s9_01_2_0_3, lg00TorsionCh_s9_01_2_0_4]), ([], 0),
      ([], 0), ([], 0)]).map fun x => x.segBeq lg00TorsionPm_s9_01_2) = some true := by
  decide +kernel

theorem lg00TorsionP_s9_01_2 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 2]
      (modelMatrixEntry (d1Models 2 lg00TMs) 0 2)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 2 1)
      = lg00TorsionPm_s9_01_2 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 78 [lg00TorsionCh_s9_01_2_0_0,
      lg00TorsionCh_s9_01_2_0_1, lg00TorsionCh_s9_01_2_0_2, lg00TorsionCh_s9_01_2_0_3,
      lg00TorsionCh_s9_01_2_0_4]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s9_01_2_0 lg00TorsionCv_s9_01_2_1 lg00TorsionCv_s9_01_2_2
      lg00TorsionCv_s9_01_2_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s9_01_2_0_0 (AllP.cons
      lg00TorsionPg_s9_01_2_0_1 (AllP.cons lg00TorsionPg_s9_01_2_0_2 AllP.nil)))) (AllP.mem
      (AllP.cons lg00TorsionPg_s9_01_2_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s9_01_2_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s9_01_2_3_0
      AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s9_01_2_0 lg00TorsionPrt_s9_01_2_1 lg00TorsionPrt_s9_01_2_2
      lg00TorsionPrt_s9_01_2_3)
    lg00TorsionPv_s9_01_2

end KAM.LG00Cert

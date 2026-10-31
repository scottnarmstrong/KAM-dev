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
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T553
public import KAM.LG00Cert.Torsion.T554
public import KAM.LG00Cert.Torsion.T555

/-!
# LG00 Torsion stage, module 556 (generated)

Pieces: Vs9_01_0 (decide), Ms9_01_0 (product), Cvs9_01_1_0 (decide), Gs9_01_1_0_0 (group),
  Rs9_01_1_0 (part), Cvs9_01_1_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s9_01_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 0] (modelMatrixEntry (d1Models 2
      lg00TMs) 0 0) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1) ![([], 0), (chunksPart
      lg00Cert.weight 128 46 [lg00TorsionCh_s9_01_0_1_0, lg00TorsionCh_s9_01_0_1_1]), ([], 0), ([],
      0)]).map fun x => x.segBeq lg00TorsionPm_s9_01_0) = some true := by
  decide +kernel

theorem lg00TorsionP_s9_01_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 0]
      (modelMatrixEntry (d1Models 2 lg00TMs) 0 0)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 1)
      = lg00TorsionPm_s9_01_0 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 46 [lg00TorsionCh_s9_01_0_1_0,
      lg00TorsionCh_s9_01_0_1_1]), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s9_01_0_0 lg00TorsionCv_s9_01_0_1 lg00TorsionCv_s9_01_0_2
      lg00TorsionCv_s9_01_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s9_01_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s9_01_0_1_0 (AllP.cons lg00TorsionPg_s9_01_0_1_1 AllP.nil))) (AllP.mem
      (AllP.cons lg00TorsionPg_s9_01_0_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s9_01_0_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s9_01_0_0 lg00TorsionPrt_s9_01_0_1 lg00TorsionPrt_s9_01_0_2
      lg00TorsionPrt_s9_01_0_3)
    lg00TorsionPv_s9_01_0

theorem lg00TorsionCv_s9_01_1_0 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 1, 1] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_01_1_0_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 1, 1]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_01_1_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 1, 1]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 1 1).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s9_01_1_1 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 1, 1] 1 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert

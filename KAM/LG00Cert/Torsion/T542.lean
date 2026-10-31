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
public import KAM.LG00Cert.Torsion.T540
public import KAM.LG00Cert.Torsion.T541

/-!
# LG00 Torsion stage, module 542 (generated)

Pieces: Rs9_00_0_2 (part), Cvs9_00_0_3 (decide), Gs9_00_0_3_0 (group), Rs9_00_0_3 (part), Vs9_00_0
  (decide), Ms9_00_0 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s9_00_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 0, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s9_00_0_3 :
    coverOk lg00Cert.cfgLow [4, 9, 0, 0, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s9_00_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 9, 0, 0, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s9_00_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 0, 0]
      ((modelMatrixEntry (d1Models 2 lg00TMs) 0 0).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s9_00_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 0, 0] (modelMatrixEntry (d1Models 2
      lg00TMs) 0 0) (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0) ![([], 0), (chunksPart
      lg00Cert.weight 128 47 [lg00TorsionCh_s9_00_0_1_0, lg00TorsionCh_s9_00_0_1_1]), ([], 0), ([],
      0)]).map fun x => x.segBeq lg00TorsionPm_s9_00_0) = some true := by
  decide +kernel

theorem lg00TorsionP_s9_00_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 9, 0, 0, 0]
      (modelMatrixEntry (d1Models 2 lg00TMs) 0 0)
      (modelMatrixEntry (modelMatOmega 2 2 lg00TS0) 0 0)
      = lg00TorsionPm_s9_00_0 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 47 [lg00TorsionCh_s9_00_0_1_0,
      lg00TorsionCh_s9_00_0_1_1]), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s9_00_0_0 lg00TorsionCv_s9_00_0_1 lg00TorsionCv_s9_00_0_2
      lg00TorsionCv_s9_00_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s9_00_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s9_00_0_1_0 (AllP.cons lg00TorsionPg_s9_00_0_1_1 AllP.nil))) (AllP.mem
      (AllP.cons lg00TorsionPg_s9_00_0_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s9_00_0_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s9_00_0_0 lg00TorsionPrt_s9_00_0_1 lg00TorsionPrt_s9_00_0_2
      lg00TorsionPrt_s9_00_0_3)
    lg00TorsionPv_s9_00_0

end KAM.LG00Cert

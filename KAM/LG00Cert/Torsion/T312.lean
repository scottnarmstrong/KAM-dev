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
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.D9
public import KAM.LG00Cert.Torsion.T308
public import KAM.LG00Cert.Torsion.T309
public import KAM.LG00Cert.Torsion.T310
public import KAM.LG00Cert.Torsion.T311

/-!
# LG00 Torsion stage, module 312 (generated)

Pieces: Rs6_01_1_3 (part), Vs6_01_1 (decide), Ms6_01_1 (product), Cvs6_10_0_0 (decide),
  Gs6_10_0_0_0 (group), Rs6_10_0_0 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s6_01_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 0, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 1).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 1 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s6_01_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 6, 0, 1, 1] (modelMatrixEntry (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 1) (modelMatrixEntry (modelMatNeg 2 2 lg00TS4)
      1 1) ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00TorsionCh_s6_01_1_2_0,
      lg00TorsionCh_s6_01_1_2_1, lg00TorsionCh_s6_01_1_2_2, lg00TorsionCh_s6_01_1_2_3,
      lg00TorsionCh_s6_01_1_2_4, lg00TorsionCh_s6_01_1_2_5]), ([], 0)]).map fun x => x.segBeq
      lg00TorsionPm_s6_01_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s6_01_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 6, 0, 1, 1]
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 1)
      (modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 1 1)
      = lg00TorsionPm_s6_01_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00TorsionCh_s6_01_1_2_0,
      lg00TorsionCh_s6_01_1_2_1, lg00TorsionCh_s6_01_1_2_2, lg00TorsionCh_s6_01_1_2_3,
      lg00TorsionCh_s6_01_1_2_4, lg00TorsionCh_s6_01_1_2_5]), ([], 0)])
    (forall_fin4 lg00TorsionCv_s6_01_1_0 lg00TorsionCv_s6_01_1_1 lg00TorsionCv_s6_01_1_2
      lg00TorsionCv_s6_01_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s6_01_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s6_01_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s6_01_1_2_0
      (AllP.cons lg00TorsionPg_s6_01_1_2_1 (AllP.cons lg00TorsionPg_s6_01_1_2_2 AllP.nil))))
      (AllP.mem (AllP.cons lg00TorsionPg_s6_01_1_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s6_01_1_0 lg00TorsionPrt_s6_01_1_1 lg00TorsionPrt_s6_01_1_2
      lg00TorsionPrt_s6_01_1_3)
    lg00TorsionPv_s6_01_1

theorem lg00TorsionCv_s6_10_0_0 :
    coverOk lg00Cert.cfgLow [4, 6, 1, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s6_10_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 6, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s6_10_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

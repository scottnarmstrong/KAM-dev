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
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T300
public import KAM.LG00Cert.Torsion.T304
public import KAM.LG00Cert.Torsion.T308
public import KAM.LG00Cert.Torsion.T312
public import KAM.LG00Cert.Torsion.T356
public import KAM.LG00Cert.Torsion.T357
public import KAM.LG00Cert.Torsion.T358
public import KAM.LG00Cert.Torsion.T359

/-!
# LG00 Torsion stage, module 360 (generated)

Pieces: Gs6_31_1_3_0 (group), Rs6_31_1_3 (part), Vs6_31_1 (decide), Ms6_31_1 (product), E6_0_0
  (entry), E6_0_1 (entry).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s6_31_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 6, 3, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 1 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s6_31_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 3, 1, 1]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 1 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s6_31_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 6, 3, 1, 1] (modelMatrixEntry (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1) (modelMatrixEntry (modelMatNeg 2 2 lg00TS4)
      1 1) ![([], 0), (chunksPart lg00Cert.weight 128 86 [lg00TorsionCh_s6_31_1_1_0,
      lg00TorsionCh_s6_31_1_1_1, lg00TorsionCh_s6_31_1_1_2, lg00TorsionCh_s6_31_1_1_3,
      lg00TorsionCh_s6_31_1_1_4, lg00TorsionCh_s6_31_1_1_5]), ([], 0), ([], 0)]).map fun x =>
      x.segBeq lg00TorsionPm_s6_31_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s6_31_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 6, 3, 1, 1]
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1)
      (modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 1 1)
      = lg00TorsionPm_s6_31_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1], [2]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 86 [lg00TorsionCh_s6_31_1_1_0,
      lg00TorsionCh_s6_31_1_1_1, lg00TorsionCh_s6_31_1_1_2, lg00TorsionCh_s6_31_1_1_3,
      lg00TorsionCh_s6_31_1_1_4, lg00TorsionCh_s6_31_1_1_5]), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s6_31_1_0 lg00TorsionCv_s6_31_1_1 lg00TorsionCv_s6_31_1_2
      lg00TorsionCv_s6_31_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s6_31_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s6_31_1_1_0 (AllP.cons lg00TorsionPg_s6_31_1_1_1 (AllP.cons
      lg00TorsionPg_s6_31_1_1_2 AllP.nil)))) (AllP.mem (AllP.cons lg00TorsionPg_s6_31_1_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s6_31_1_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s6_31_1_0 lg00TorsionPrt_s6_31_1_1 lg00TorsionPrt_s6_31_1_2
      lg00TorsionPrt_s6_31_1_3)
    lg00TorsionPv_s6_31_1

theorem lg00TE_6_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 0 0 = modelMatrixEntry lg00TS6 0 0
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_00_0, lg00TorsionPm_s6_00_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_00_0 lg00TorsionP_s6_00_1)
    (by decide +kernel)

theorem lg00TE_6_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 6] 2 (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) (modelMatNeg 2 2 lg00TS4) 0 1 = modelMatrixEntry lg00TS6 0 1
      :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s6_01_0, lg00TorsionPm_s6_01_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s6_01_0 lg00TorsionP_s6_01_1)
    (by decide +kernel)

end KAM.LG00Cert

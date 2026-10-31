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
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.T194
public import KAM.LG00Cert.Torsion.T197
public import KAM.LG00Cert.Torsion.T201
public import KAM.LG00Cert.Torsion.T204
public import KAM.LG00Cert.Torsion.T208
public import KAM.LG00Cert.Torsion.T211
public import KAM.LG00Cert.Torsion.T214
public import KAM.LG00Cert.Torsion.T215
public import KAM.LG00Cert.Torsion.T216
public import KAM.LG00Cert.Torsion.T217

/-!
# LG00 Torsion stage, module 218 (generated)

Pieces: Ms3_11_1 (product), E3_0_0 (entry), E3_0_1 (entry), E3_1_0 (entry), E3_1_1 (entry), S3
  (stage), Cvs4_00_0_0 (decide), Gs4_00_0_0_0 (group), Rs4_00_0_0 (part), Cvs4_00_0_1 (decide),
  Gs4_00_0_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionP_s3_11_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 1]
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1)
      (modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1 1)
      = lg00TorsionPm_s3_11_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 69 [lg00TorsionCh_s3_11_1_2_0,
      lg00TorsionCh_s3_11_1_2_1, lg00TorsionCh_s3_11_1_2_2, lg00TorsionCh_s3_11_1_2_3]), ([], 0)])
    (forall_fin4 lg00TorsionCv_s3_11_1_0 lg00TorsionCv_s3_11_1_1 lg00TorsionCv_s3_11_1_2
      lg00TorsionCv_s3_11_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s3_11_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s3_11_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s3_11_1_2_0
      (AllP.cons lg00TorsionPg_s3_11_1_2_1 AllP.nil))) (AllP.mem (AllP.cons
      lg00TorsionPg_s3_11_1_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s3_11_1_0 lg00TorsionPrt_s3_11_1_1 lg00TorsionPrt_s3_11_1_2
      lg00TorsionPrt_s3_11_1_3)
    lg00TorsionPv_s3_11_1

theorem lg00TE_3_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 3] 2 (gramInvModels 2
      lg00Cert.gramInv lg00TEps) (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
      0 = modelMatrixEntry lg00TS3 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s3_00_0, lg00TorsionPm_s3_00_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s3_00_0 lg00TorsionP_s3_00_1)
    (by decide +kernel)

theorem lg00TE_3_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 3] 2 (gramInvModels 2
      lg00Cert.gramInv lg00TEps) (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
      1 = modelMatrixEntry lg00TS3 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s3_01_0, lg00TorsionPm_s3_01_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s3_01_0 lg00TorsionP_s3_01_1)
    (by decide +kernel)

theorem lg00TE_3_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 3] 2 (gramInvModels 2
      lg00Cert.gramInv lg00TEps) (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
      0 = modelMatrixEntry lg00TS3 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s3_10_0, lg00TorsionPm_s3_10_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s3_10_0 lg00TorsionP_s3_10_1)
    (by decide +kernel)

theorem lg00TE_3_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 3] 2 (gramInvModels 2
      lg00Cert.gramInv lg00TEps) (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
      1 = modelMatrixEntry lg00TS3 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s3_11_0, lg00TorsionPm_s3_11_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s3_11_0 lg00TorsionP_s3_11_1)
    (by decide +kernel)

theorem lg00TStage_3 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 3] 2 2 2 (gramInvModels 2
      lg00Cert.gramInv lg00TEps) (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) =
      lg00TS3 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_two (forall_lt_two lg00TE_3_0_0 lg00TE_3_0_1) (forall_lt_two lg00TE_3_1_0
      lg00TE_3_1_1))

theorem lg00TorsionCv_s4_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 4, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s4_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 4, 0, 0, 0]
      ((modelMatrixEntry (lg00TS3) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s4_00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 4, 0, 0, 0]
      ((modelMatrixEntry (lg00TS3) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s4_00_0_1 :
    coverOk lg00Cert.cfgLow [4, 4, 0, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s4_00_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 4, 0, 0, 0]
      ((modelMatrixEntry (lg00TS3) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert

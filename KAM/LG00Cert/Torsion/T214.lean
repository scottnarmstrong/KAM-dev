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
public import KAM.LG00Cert.Torsion.T211
public import KAM.LG00Cert.Torsion.T212
public import KAM.LG00Cert.Torsion.T213

/-!
# LG00 Torsion stage, module 214 (generated)

Pieces: Gs3_11_0_3_0 (group), Rs3_11_0_3 (part), Vs3_11_0 (decide), Ms3_11_0 (product), Cvs3_11_1_0
  (decide), Gs3_11_1_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s3_11_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 3, 1, 1, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s3_11_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 0]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0
        1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s3_11_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 0] (modelMatrixEntry (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 1 0) (modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc
      2 2 lg00TS1 lg00TS2) 0 1) ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 69
      [lg00TorsionCh_s3_11_0_2_0, lg00TorsionCh_s3_11_0_2_1, lg00TorsionCh_s3_11_0_2_2,
      lg00TorsionCh_s3_11_0_2_3]), ([], 0)]).map fun x => x.segBeq lg00TorsionPm_s3_11_0) = some
      true := by
  decide +kernel

theorem lg00TorsionP_s3_11_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 3, 1, 1, 0]
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0)
      (modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 0 1)
      = lg00TorsionPm_s3_11_0 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 69 [lg00TorsionCh_s3_11_0_2_0,
      lg00TorsionCh_s3_11_0_2_1, lg00TorsionCh_s3_11_0_2_2, lg00TorsionCh_s3_11_0_2_3]), ([], 0)])
    (forall_fin4 lg00TorsionCv_s3_11_0_0 lg00TorsionCv_s3_11_0_1 lg00TorsionCv_s3_11_0_2
      lg00TorsionCv_s3_11_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s3_11_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s3_11_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s3_11_0_2_0
      (AllP.cons lg00TorsionPg_s3_11_0_2_1 AllP.nil))) (AllP.mem (AllP.cons
      lg00TorsionPg_s3_11_0_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s3_11_0_0 lg00TorsionPrt_s3_11_0_1 lg00TorsionPrt_s3_11_0_2
      lg00TorsionPrt_s3_11_0_3)
    lg00TorsionPv_s3_11_0

theorem lg00TorsionCv_s3_11_1_0 :
    coverOk lg00Cert.cfgLow [4, 3, 1, 1, 1] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s3_11_1_0_0 :
    groupOk lg00Cert.cfgLow [4, 3, 1, 1, 1]
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1).poly)
      ((modelMatrixEntry (modelMatAdd lg00Cert.weight lg00Cert.piEnc 2 2 lg00TS1 lg00TS2) 1
        1).poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert

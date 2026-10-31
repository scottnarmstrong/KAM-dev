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
public import KAM.LG00Cert.Torsion.T15
public import KAM.LG00Cert.Torsion.T16
public import KAM.LG00Cert.Torsion.T17
public import KAM.LG00Cert.Torsion.T18

/-!
# LG00 Torsion stage, module 19 (generated)

Pieces: Rs0_10_0_2 (part), Cvs0_10_0_3 (decide), Gs0_10_0_3_0 (group), Rs0_10_0_3 (part), Vs0_10_0
  (decide), Ms0_10_0 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPrt_s0_10_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s0_10_0_3 :
    coverOk lg00Cert.cfgLow [4, 0, 1, 0, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s0_10_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 0, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s0_10_0_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s0_10_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 0, 0] (modelMatrixEntry (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0) (modelMatrixEntry (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 0 0) ![(chunksPart lg00Cert.weight 128 78
      [lg00TorsionCh_s0_10_0_0_0, lg00TorsionCh_s0_10_0_0_1, lg00TorsionCh_s0_10_0_0_2,
      lg00TorsionCh_s0_10_0_0_3, lg00TorsionCh_s0_10_0_0_4]), ([], 0), ([], 0), ([], 0)]).map fun x
      => x.segBeq lg00TorsionPm_s0_10_0) = some true := by
  decide +kernel

theorem lg00TorsionP_s0_10_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 0, 0]
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0)
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0)
      = lg00TorsionPm_s0_10_0 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 78 [lg00TorsionCh_s0_10_0_0_0,
      lg00TorsionCh_s0_10_0_0_1, lg00TorsionCh_s0_10_0_0_2, lg00TorsionCh_s0_10_0_0_3,
      lg00TorsionCh_s0_10_0_0_4]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s0_10_0_0 lg00TorsionCv_s0_10_0_1 lg00TorsionCv_s0_10_0_2
      lg00TorsionCv_s0_10_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s0_10_0_0_0 (AllP.cons
      lg00TorsionPg_s0_10_0_0_1 (AllP.cons lg00TorsionPg_s0_10_0_0_2 AllP.nil)))) (AllP.mem
      (AllP.cons lg00TorsionPg_s0_10_0_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s0_10_0_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s0_10_0_3_0
      AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s0_10_0_0 lg00TorsionPrt_s0_10_0_1 lg00TorsionPrt_s0_10_0_2
      lg00TorsionPrt_s0_10_0_3)
    lg00TorsionPv_s0_10_0

end KAM.LG00Cert

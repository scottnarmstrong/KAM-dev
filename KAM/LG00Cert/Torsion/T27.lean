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
public import KAM.LG00Cert.Torsion.T23
public import KAM.LG00Cert.Torsion.T24
public import KAM.LG00Cert.Torsion.T25
public import KAM.LG00Cert.Torsion.T26

/-!
# LG00 Torsion stage, module 27 (generated)

Pieces: Vs0_11_0 (decide), Ms0_11_0 (product), Cvs0_11_1_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s0_11_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 1, 0] (modelMatrixEntry (dkModels 2
      lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0) (modelMatrixEntry (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 0 1) ![(chunksPart lg00Cert.weight 128 77
      [lg00TorsionCh_s0_11_0_0_0, lg00TorsionCh_s0_11_0_0_1, lg00TorsionCh_s0_11_0_0_2,
      lg00TorsionCh_s0_11_0_0_3, lg00TorsionCh_s0_11_0_0_4]), ([], 0), ([], 0), ([], 0)]).map fun x
      => x.segBeq lg00TorsionPm_s0_11_0) = some true := by
  decide +kernel

theorem lg00TorsionP_s0_11_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 0, 1, 1, 0]
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0)
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1)
      = lg00TorsionPm_s0_11_0 :=
  mul_eq_of_parts
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 77 [lg00TorsionCh_s0_11_0_0_0,
      lg00TorsionCh_s0_11_0_0_1, lg00TorsionCh_s0_11_0_0_2, lg00TorsionCh_s0_11_0_0_3,
      lg00TorsionCh_s0_11_0_0_4]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s0_11_0_0 lg00TorsionCv_s0_11_0_1 lg00TorsionCv_s0_11_0_2
      lg00TorsionCv_s0_11_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s0_11_0_0_0 (AllP.cons
      lg00TorsionPg_s0_11_0_0_1 AllP.nil))) (AllP.mem (AllP.cons lg00TorsionPg_s0_11_0_1_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s0_11_0_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s0_11_0_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s0_11_0_0 lg00TorsionPrt_s0_11_0_1 lg00TorsionPrt_s0_11_0_2
      lg00TorsionPrt_s0_11_0_3)
    lg00TorsionPv_s0_11_0

theorem lg00TorsionCv_s0_11_1_0 :
    coverOk lg00Cert.cfgLow [4, 0, 1, 1, 1] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert

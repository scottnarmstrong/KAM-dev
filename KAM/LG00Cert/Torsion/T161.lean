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
public import KAM.LG00Cert.Torsion.D4
public import KAM.LG00Cert.Torsion.T157
public import KAM.LG00Cert.Torsion.T158
public import KAM.LG00Cert.Torsion.T159
public import KAM.LG00Cert.Torsion.T160

/-!
# LG00 Torsion stage, module 161 (generated)

Pieces: Vs2_10_0 (decide), Ms2_10_0 (product), Cvs2_10_1_0 (decide), Gs2_10_1_0_0 (group),
  Rs2_10_1_0 (part), Cvs2_10_1_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s2_10_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 0, 0] (modelMatrixEntry (modelMatTranspose
      (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc)) 1 0) (modelMatrixEntry
      (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc) 0 0) ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84
      [lg00TorsionCh_s2_10_0_2_0, lg00TorsionCh_s2_10_0_2_1, lg00TorsionCh_s2_10_0_2_2,
      lg00TorsionCh_s2_10_0_2_3, lg00TorsionCh_s2_10_0_2_4]), ([], 0)]).map fun x => x.segBeq
      lg00TorsionPm_s2_10_0) = some true := by
  decide +kernel

theorem lg00TorsionP_s2_10_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 0, 0]
      (modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 0)
      (modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0)
      = lg00TorsionPm_s2_10_0 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84 [lg00TorsionCh_s2_10_0_2_0,
      lg00TorsionCh_s2_10_0_2_1, lg00TorsionCh_s2_10_0_2_2, lg00TorsionCh_s2_10_0_2_3,
      lg00TorsionCh_s2_10_0_2_4]), ([], 0)])
    (forall_fin4 lg00TorsionCv_s2_10_0_0 lg00TorsionCv_s2_10_0_1 lg00TorsionCv_s2_10_0_2
      lg00TorsionCv_s2_10_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s2_10_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s2_10_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s2_10_0_2_0
      (AllP.cons lg00TorsionPg_s2_10_0_2_1 (AllP.cons lg00TorsionPg_s2_10_0_2_2 AllP.nil))))
      (AllP.mem (AllP.cons lg00TorsionPg_s2_10_0_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s2_10_0_0 lg00TorsionPrt_s2_10_0_1 lg00TorsionPrt_s2_10_0_2
      lg00TorsionPrt_s2_10_0_3)
    lg00TorsionPv_s2_10_0

theorem lg00TorsionCv_s2_10_1_0 :
    coverOk lg00Cert.cfgLow [4, 2, 1, 0, 1] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_10_1_0_0 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 0, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 1).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s2_10_1_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 0, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 1).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s2_10_1_1 :
    coverOk lg00Cert.cfgLow [4, 2, 1, 0, 1] 1 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

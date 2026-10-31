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
public import KAM.LG00Cert.Torsion.D4
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.T129
public import KAM.LG00Cert.Torsion.T133
public import KAM.LG00Cert.Torsion.T137
public import KAM.LG00Cert.Torsion.T141
public import KAM.LG00Cert.Torsion.T145
public import KAM.LG00Cert.Torsion.T149
public import KAM.LG00Cert.Torsion.T153
public import KAM.LG00Cert.Torsion.T157
public import KAM.LG00Cert.Torsion.T161
public import KAM.LG00Cert.Torsion.T165
public import KAM.LG00Cert.Torsion.T169
public import KAM.LG00Cert.Torsion.T173
public import KAM.LG00Cert.Torsion.T177
public import KAM.LG00Cert.Torsion.T181
public import KAM.LG00Cert.Torsion.T185
public import KAM.LG00Cert.Torsion.T186
public import KAM.LG00Cert.Torsion.T187
public import KAM.LG00Cert.Torsion.T188

/-!
# LG00 Torsion stage, module 189 (generated)

Pieces: Vs2_11_3 (decide), Ms2_11_3 (product), E2_0_0 (entry), E2_0_1 (entry), E2_1_0 (entry),
  E2_1_1 (entry).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s2_11_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 1, 3] (modelMatrixEntry (modelMatTranspose
      (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc)) 1 3) (modelMatrixEntry
      (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc) 3 1) ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84
      [lg00TorsionCh_s2_11_3_3_0, lg00TorsionCh_s2_11_3_3_1, lg00TorsionCh_s2_11_3_3_2,
      lg00TorsionCh_s2_11_3_3_3, lg00TorsionCh_s2_11_3_3_4])]).map fun x => x.segBeq
      lg00TorsionPm_s2_11_3) = some true := by
  decide +kernel

theorem lg00TorsionP_s2_11_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 1, 3]
      (modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 3)
      (modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 3 1)
      = lg00TorsionPm_s2_11_3 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84
      [lg00TorsionCh_s2_11_3_3_0, lg00TorsionCh_s2_11_3_3_1, lg00TorsionCh_s2_11_3_3_2,
      lg00TorsionCh_s2_11_3_3_3, lg00TorsionCh_s2_11_3_3_4])])
    (forall_fin4 lg00TorsionCv_s2_11_3_0 lg00TorsionCv_s2_11_3_1 lg00TorsionCv_s2_11_3_2
      lg00TorsionCv_s2_11_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s2_11_3_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s2_11_3_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s2_11_3_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s2_11_3_3_0 (AllP.cons
      lg00TorsionPg_s2_11_3_3_1 (AllP.cons lg00TorsionPg_s2_11_3_3_2 AllP.nil)))))
    (forall_fin4 lg00TorsionPrt_s2_11_3_0 lg00TorsionPrt_s2_11_3_1 lg00TorsionPrt_s2_11_3_2
      lg00TorsionPrt_s2_11_3_3)
    lg00TorsionPv_s2_11_3

theorem lg00TE_2_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 2] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc)) (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0 =
      modelMatrixEntry lg00TS2 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s2_00_0, lg00TorsionPm_s2_00_1,
    lg00TorsionPm_s2_00_2, lg00TorsionPm_s2_00_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s2_00_0 lg00TorsionP_s2_00_1 lg00TorsionP_s2_00_2
      lg00TorsionP_s2_00_3)
    (by decide +kernel)

theorem lg00TE_2_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 2] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc)) (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 1 =
      modelMatrixEntry lg00TS2 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s2_01_0, lg00TorsionPm_s2_01_1,
    lg00TorsionPm_s2_01_2, lg00TorsionPm_s2_01_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s2_01_0 lg00TorsionP_s2_01_1 lg00TorsionP_s2_01_2
      lg00TorsionP_s2_01_3)
    (by decide +kernel)

theorem lg00TE_2_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 2] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc)) (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0 =
      modelMatrixEntry lg00TS2 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s2_10_0, lg00TorsionPm_s2_10_1,
    lg00TorsionPm_s2_10_2, lg00TorsionPm_s2_10_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s2_10_0 lg00TorsionP_s2_10_1 lg00TorsionP_s2_10_2
      lg00TorsionP_s2_10_3)
    (by decide +kernel)

theorem lg00TE_2_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 2] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc)) (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 1 =
      modelMatrixEntry lg00TS2 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s2_11_0, lg00TorsionPm_s2_11_1,
    lg00TorsionPm_s2_11_2, lg00TorsionPm_s2_11_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s2_11_0 lg00TorsionP_s2_11_1 lg00TorsionP_s2_11_2
      lg00TorsionP_s2_11_3)
    (by decide +kernel)

end KAM.LG00Cert

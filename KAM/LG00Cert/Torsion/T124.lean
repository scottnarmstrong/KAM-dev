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
public import KAM.LG00Cert.Torsion.D2
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.T100
public import KAM.LG00Cert.Torsion.T104
public import KAM.LG00Cert.Torsion.T108
public import KAM.LG00Cert.Torsion.T112
public import KAM.LG00Cert.Torsion.T116
public import KAM.LG00Cert.Torsion.T120
public import KAM.LG00Cert.Torsion.T121
public import KAM.LG00Cert.Torsion.T122
public import KAM.LG00Cert.Torsion.T123
public import KAM.LG00Cert.Torsion.T64
public import KAM.LG00Cert.Torsion.T68
public import KAM.LG00Cert.Torsion.T72
public import KAM.LG00Cert.Torsion.T76
public import KAM.LG00Cert.Torsion.T80
public import KAM.LG00Cert.Torsion.T84
public import KAM.LG00Cert.Torsion.T88
public import KAM.LG00Cert.Torsion.T92
public import KAM.LG00Cert.Torsion.T96

/-!
# LG00 Torsion stage, module 124 (generated)

Pieces: Vs1_11_3 (decide), Ms1_11_3 (product), E1_0_0 (entry), E1_0_1 (entry), E1_1_0 (entry),
  E1_1_1 (entry).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPv_s1_11_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 1, 1, 1, 3] (modelMatrixEntry (modelMatTranspose
      (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight
      lg00Cert.cfgLow lg00Cert.piEnc)) 1 3) (modelMatrixEntry (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) 3 1) ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84
      [lg00TorsionCh_s1_11_3_2_0, lg00TorsionCh_s1_11_3_2_1, lg00TorsionCh_s1_11_3_2_2,
      lg00TorsionCh_s1_11_3_2_3, lg00TorsionCh_s1_11_3_2_4]), ([], 0)]).map fun x => x.segBeq
      lg00TorsionPm_s1_11_3) = some true := by
  decide +kernel

theorem lg00TorsionP_s1_11_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 1, 1, 1, 3]
      (modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox
        lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) 1 3)
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 3 1)
      = lg00TorsionPm_s1_11_3 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84 [lg00TorsionCh_s1_11_3_2_0,
      lg00TorsionCh_s1_11_3_2_1, lg00TorsionCh_s1_11_3_2_2, lg00TorsionCh_s1_11_3_2_3,
      lg00TorsionCh_s1_11_3_2_4]), ([], 0)])
    (forall_fin4 lg00TorsionCv_s1_11_3_0 lg00TorsionCv_s1_11_3_1 lg00TorsionCv_s1_11_3_2
      lg00TorsionCv_s1_11_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s1_11_3_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s1_11_3_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s1_11_3_2_0
      (AllP.cons lg00TorsionPg_s1_11_3_2_1 (AllP.cons lg00TorsionPg_s1_11_3_2_2 AllP.nil))))
      (AllP.mem (AllP.cons lg00TorsionPg_s1_11_3_3_0 AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s1_11_3_0 lg00TorsionPrt_s1_11_3_1 lg00TorsionPrt_s1_11_3_2
      lg00TorsionPrt_s1_11_3_3)
    lg00TorsionPv_s1_11_3

theorem lg00TE_1_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 1] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight
      lg00Cert.cfgLow lg00Cert.piEnc)) (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 0
      = modelMatrixEntry lg00TS1 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s1_00_0, lg00TorsionPm_s1_00_1,
    lg00TorsionPm_s1_00_2, lg00TorsionPm_s1_00_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s1_00_0 lg00TorsionP_s1_00_1 lg00TorsionP_s1_00_2
      lg00TorsionP_s1_00_3)
    (by decide +kernel)

theorem lg00TE_1_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 1] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight
      lg00Cert.cfgLow lg00Cert.piEnc)) (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 0 1
      = modelMatrixEntry lg00TS1 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s1_01_0, lg00TorsionPm_s1_01_1,
    lg00TorsionPm_s1_01_2, lg00TorsionPm_s1_01_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s1_01_0 lg00TorsionP_s1_01_1 lg00TorsionP_s1_01_2
      lg00TorsionP_s1_01_3)
    (by decide +kernel)

theorem lg00TE_1_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 1] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight
      lg00Cert.cfgLow lg00Cert.piEnc)) (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0
      = modelMatrixEntry lg00TS1 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s1_10_0, lg00TorsionPm_s1_10_1,
    lg00TorsionPm_s1_10_2, lg00TorsionPm_s1_10_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s1_10_0 lg00TorsionP_s1_10_1 lg00TorsionP_s1_10_2
      lg00TorsionP_s1_10_3)
    (by decide +kernel)

theorem lg00TE_1_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 1] (2 + 2) (modelMatTranspose (2
      + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight
      lg00Cert.cfgLow lg00Cert.piEnc)) (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 1
      = modelMatrixEntry lg00TS1 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s1_11_0, lg00TorsionPm_s1_11_1,
    lg00TorsionPm_s1_11_2, lg00TorsionPm_s1_11_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s1_11_0 lg00TorsionP_s1_11_1 lg00TorsionP_s1_11_2
      lg00TorsionP_s1_11_3)
    (by decide +kernel)

end KAM.LG00Cert

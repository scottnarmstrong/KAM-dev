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
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T247
public import KAM.LG00Cert.Torsion.T250
public import KAM.LG00Cert.Torsion.T253
public import KAM.LG00Cert.Torsion.T256
public import KAM.LG00Cert.Torsion.T260
public import KAM.LG00Cert.Torsion.T263
public import KAM.LG00Cert.Torsion.T266
public import KAM.LG00Cert.Torsion.T269
public import KAM.LG00Cert.Torsion.T273
public import KAM.LG00Cert.Torsion.T276
public import KAM.LG00Cert.Torsion.T279
public import KAM.LG00Cert.Torsion.T282
public import KAM.LG00Cert.Torsion.T286
public import KAM.LG00Cert.Torsion.T289
public import KAM.LG00Cert.Torsion.T292
public import KAM.LG00Cert.Torsion.T295

/-!
# LG00 Torsion stage, module 296 (generated)

Pieces: E5_0_0 (entry), E5_0_1 (entry), E5_1_0 (entry), E5_1_1 (entry), E5_2_0 (entry), E5_2_1
  (entry), E5_3_0 (entry), E5_3_1 (entry), S5 (stage), Cvs6_00_0_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TE_5_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0 = modelMatrixEntry lg00TS5 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_00_0, lg00TorsionPm_s5_00_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_00_0 lg00TorsionP_s5_00_1)
    (by decide +kernel)

theorem lg00TE_5_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1 = modelMatrixEntry lg00TS5 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_01_0, lg00TorsionPm_s5_01_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_01_0 lg00TorsionP_s5_01_1)
    (by decide +kernel)

theorem lg00TE_5_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0 = modelMatrixEntry lg00TS5 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_10_0, lg00TorsionPm_s5_10_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_10_0 lg00TorsionP_s5_10_1)
    (by decide +kernel)

theorem lg00TE_5_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 1 = modelMatrixEntry lg00TS5 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_11_0, lg00TorsionPm_s5_11_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_11_0 lg00TorsionP_s5_11_1)
    (by decide +kernel)

theorem lg00TE_5_2_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 2 0 = modelMatrixEntry lg00TS5 2 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_20_0, lg00TorsionPm_s5_20_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_20_0 lg00TorsionP_s5_20_1)
    (by decide +kernel)

theorem lg00TE_5_2_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 2 1 = modelMatrixEntry lg00TS5 2 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_21_0, lg00TorsionPm_s5_21_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_21_0 lg00TorsionP_s5_21_1)
    (by decide +kernel)

theorem lg00TE_5_3_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 3 0 = modelMatrixEntry lg00TS5 3 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_30_0, lg00TorsionPm_s5_30_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_30_0 lg00TorsionP_s5_30_1)
    (by decide +kernel)

theorem lg00TE_5_3_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] 2 (dkwModels 2 lg00Cert.emb
      lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) 3 1 = modelMatrixEntry lg00TS5 3 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s5_31_0, lg00TorsionPm_s5_31_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s5_31_0 lg00TorsionP_s5_31_1)
    (by decide +kernel)

theorem lg00TStage_5 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 5] (2 + 2) 2 2 (dkwModels 2
      lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc) (gramInvModels 2 lg00Cert.gramInv lg00TEps) = lg00TS5 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_four (forall_lt_two lg00TE_5_0_0 lg00TE_5_0_1) (forall_lt_two lg00TE_5_1_0
      lg00TE_5_1_1) (forall_lt_two lg00TE_5_2_0 lg00TE_5_2_1) (forall_lt_two lg00TE_5_3_0
      lg00TE_5_3_1))

theorem lg00TorsionCv_s6_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 6, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

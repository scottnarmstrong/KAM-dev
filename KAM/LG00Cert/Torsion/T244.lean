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
public import KAM.LG00Cert.Torsion.T221
public import KAM.LG00Cert.Torsion.T224
public import KAM.LG00Cert.Torsion.T227
public import KAM.LG00Cert.Torsion.T230
public import KAM.LG00Cert.Torsion.T234
public import KAM.LG00Cert.Torsion.T237
public import KAM.LG00Cert.Torsion.T240
public import KAM.LG00Cert.Torsion.T243

/-!
# LG00 Torsion stage, module 244 (generated)

Pieces: E4_0_0 (entry), E4_0_1 (entry), E4_1_0 (entry), E4_1_1 (entry), S4 (stage), Cvs5_00_0_0
  (decide), Gs5_00_0_0_0 (group), Rs5_00_0_0 (part), Cvs5_00_0_1 (decide), Gs5_00_0_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TE_4_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 4] 2 (lg00TS3) (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 0 0 = modelMatrixEntry lg00TS4 0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s4_00_0, lg00TorsionPm_s4_00_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s4_00_0 lg00TorsionP_s4_00_1)
    (by decide +kernel)

theorem lg00TE_4_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 4] 2 (lg00TS3) (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 0 1 = modelMatrixEntry lg00TS4 0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s4_01_0, lg00TorsionPm_s4_01_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s4_01_0 lg00TorsionP_s4_01_1)
    (by decide +kernel)

theorem lg00TE_4_1_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 4] 2 (lg00TS3) (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 1 0 = modelMatrixEntry lg00TS4 1 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s4_10_0, lg00TorsionPm_s4_10_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s4_10_0 lg00TorsionP_s4_10_1)
    (by decide +kernel)

theorem lg00TE_4_1_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 4] 2 (lg00TS3) (gramInvModels 2
      lg00Cert.gramInv lg00TEps) 1 1 = modelMatrixEntry lg00TS4 1 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s4_11_0, lg00TorsionPm_s4_11_1]) (by decide +kernel)
    (forall_lt_two lg00TorsionP_s4_11_0 lg00TorsionP_s4_11_1)
    (by decide +kernel)

theorem lg00TStage_4 :
    modelMatMul lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 4] 2 2 2 (lg00TS3)
      (gramInvModels 2 lg00Cert.gramInv lg00TEps) = lg00TS4 :=
  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (forall_lt_two (forall_lt_two lg00TE_4_0_0 lg00TE_4_0_1) (forall_lt_two lg00TE_4_1_0
      lg00TE_4_1_1))

theorem lg00TorsionCv_s5_00_0_0 :
    coverOk lg00Cert.cfgLow [4, 5, 0, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_00_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 5, 0, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_00_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 0, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s5_00_0_1 :
    coverOk lg00Cert.cfgLow [4, 5, 0, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_00_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 5, 0, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 0 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert

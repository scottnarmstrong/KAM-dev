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
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D14
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T479
public import KAM.LG00Cert.Torsion.T483
public import KAM.LG00Cert.Torsion.T487
public import KAM.LG00Cert.Torsion.T491
public import KAM.LG00Cert.Torsion.T495
public import KAM.LG00Cert.Torsion.T499
public import KAM.LG00Cert.Torsion.T503
public import KAM.LG00Cert.Torsion.T507
public import KAM.LG00Cert.Torsion.T535
public import KAM.LG00Cert.Torsion.T536
public import KAM.LG00Cert.Torsion.T537
public import KAM.LG00Cert.Torsion.T538

/-!
# LG00 Torsion stage, module 539 (generated)

Pieces: Gs8_11_3_3_0 (group), Rs8_11_3_3 (part), Vs8_11_3 (decide), Ms8_11_3 (product), E8_0_0
  (entry), E8_0_1 (entry).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s8_11_3_3_0 :
    groupOk lg00Cert.cfgLow [4, 8, 1, 1, 3]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 3 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s8_11_3_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 8, 1, 1, 3]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 3).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 3 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s8_11_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 8, 1, 1, 3] (modelMatrixEntry (modelMatTranspose
      (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 3) (modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2
      (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 3 1) ![(chunksPart
      lg00Cert.weight 128 76 [lg00TorsionCh_s8_11_3_0_0, lg00TorsionCh_s8_11_3_0_1,
      lg00TorsionCh_s8_11_3_0_2, lg00TorsionCh_s8_11_3_0_3]), ([], 0), ([], 0), ([], 0)]).map fun x
      => x.segBeq lg00TorsionPm_s8_11_3) = some true := by
  decide +kernel

theorem lg00TorsionP_s8_11_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 8, 1, 1, 3]
      (modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 3)
      (modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 3 1)
      = lg00TorsionPm_s8_11_3 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 76 [lg00TorsionCh_s8_11_3_0_0,
      lg00TorsionCh_s8_11_3_0_1, lg00TorsionCh_s8_11_3_0_2, lg00TorsionCh_s8_11_3_0_3]), ([], 0),
      ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s8_11_3_0 lg00TorsionCv_s8_11_3_1 lg00TorsionCv_s8_11_3_2
      lg00TorsionCv_s8_11_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s8_11_3_0_0 (AllP.cons
      lg00TorsionPg_s8_11_3_0_1 (AllP.cons lg00TorsionPg_s8_11_3_0_2 AllP.nil)))) (AllP.mem
      (AllP.cons lg00TorsionPg_s8_11_3_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s8_11_3_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s8_11_3_3_0
      AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s8_11_3_0 lg00TorsionPrt_s8_11_3_1 lg00TorsionPrt_s8_11_3_2
      lg00TorsionPrt_s8_11_3_3)
    lg00TorsionPv_s8_11_3

theorem lg00TE_8_0_0 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 8] (2 + 2) (modelMatTranspose (2
      + 2) 2 (modelMatOmega 2 2 lg00TS0)) (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
      lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 0 0 = modelMatrixEntry lg00TS8
      0 0 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s8_00_0, lg00TorsionPm_s8_00_1,
    lg00TorsionPm_s8_00_2, lg00TorsionPm_s8_00_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s8_00_0 lg00TorsionP_s8_00_1 lg00TorsionP_s8_00_2
      lg00TorsionP_s8_00_3)
    (by decide +kernel)

theorem lg00TE_8_0_1 :
    matMulEntry lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc [4, 8] (2 + 2) (modelMatTranspose (2
      + 2) 2 (modelMatOmega 2 2 lg00TS0)) (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
      lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 0 1 = modelMatrixEntry lg00TS8
      0 1 :=
  matMulEntry_eq_of_list (ps := [lg00TorsionPm_s8_01_0, lg00TorsionPm_s8_01_1,
    lg00TorsionPm_s8_01_2, lg00TorsionPm_s8_01_3]) (by decide +kernel)
    (forall_lt_four lg00TorsionP_s8_01_0 lg00TorsionP_s8_01_1 lg00TorsionP_s8_01_2
      lg00TorsionP_s8_01_3)
    (by decide +kernel)

end KAM.LG00Cert

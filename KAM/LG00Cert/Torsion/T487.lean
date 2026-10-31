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
public import KAM.LG00Cert.Torsion.D10
public import KAM.LG00Cert.Torsion.D13
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T483
public import KAM.LG00Cert.Torsion.T484
public import KAM.LG00Cert.Torsion.T485
public import KAM.LG00Cert.Torsion.T486

/-!
# LG00 Torsion stage, module 487 (generated)

Pieces: Cvs8_00_2_3 (decide), Gs8_00_2_3_0 (group), Rs8_00_2_3 (part), Vs8_00_2 (decide), Ms8_00_2
  (product), Cvs8_00_3_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCv_s8_00_2_3 :
    coverOk lg00Cert.cfgLow [4, 8, 0, 0, 2] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s8_00_2_3_0 :
    groupOk lg00Cert.cfgLow [4, 8, 0, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 0 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 2 0).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s8_00_2_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 8, 0, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 0 2).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 2 0).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionPv_s8_00_2 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 8, 0, 0, 2] (modelMatrixEntry (modelMatTranspose
      (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 0 2) (modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd
      lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2
      (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 2 0) ![(chunksPart
      lg00Cert.weight 128 76 [lg00TorsionCh_s8_00_2_0_0, lg00TorsionCh_s8_00_2_0_1,
      lg00TorsionCh_s8_00_2_0_2, lg00TorsionCh_s8_00_2_0_3]), ([], 0), ([], 0), ([], 0)]).map fun x
      => x.segBeq lg00TorsionPm_s8_00_2) = some true := by
  decide +kernel

theorem lg00TorsionP_s8_00_2 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 8, 0, 0, 2]
      (modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 0 2)
      (modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 2 0)
      = lg00TorsionPm_s8_00_2 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 76 [lg00TorsionCh_s8_00_2_0_0,
      lg00TorsionCh_s8_00_2_0_1, lg00TorsionCh_s8_00_2_0_2, lg00TorsionCh_s8_00_2_0_3]), ([], 0),
      ([], 0), ([], 0)])
    (forall_fin4 lg00TorsionCv_s8_00_2_0 lg00TorsionCv_s8_00_2_1 lg00TorsionCv_s8_00_2_2
      lg00TorsionCv_s8_00_2_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s8_00_2_0_0 (AllP.cons
      lg00TorsionPg_s8_00_2_0_1 (AllP.cons lg00TorsionPg_s8_00_2_0_2 AllP.nil)))) (AllP.mem
      (AllP.cons lg00TorsionPg_s8_00_2_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s8_00_2_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s8_00_2_3_0
      AllP.nil)))
    (forall_fin4 lg00TorsionPrt_s8_00_2_0 lg00TorsionPrt_s8_00_2_1 lg00TorsionPrt_s8_00_2_2
      lg00TorsionPrt_s8_00_2_3)
    lg00TorsionPv_s8_00_2

theorem lg00TorsionCv_s8_00_3_0 :
    coverOk lg00Cert.cfgLow [4, 8, 0, 0, 3] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert

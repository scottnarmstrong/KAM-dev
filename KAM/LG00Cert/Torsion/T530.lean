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
public import KAM.LG00Cert.Torsion.D14
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.T529

/-!
# LG00 Torsion stage, module 530 (generated)

Pieces: Cs8_11_1_1_3 (chunk), Hs8_11_1_1 (head), Rs8_11_1_1 (part), Cvs8_11_1_2 (decide),
  Gs8_11_1_2_0 (group), Rs8_11_1_2 (part), Cvs8_11_1_3 (decide), Gs8_11_1_3_0 (group), Rs8_11_1_3
  (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s8_11_1_1_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 8, 1, 1, 1] 1 75 4500 lg00TorsionCh_s8_11_1_1_3 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s8_11_1_1 :
    partHeadOk lg00Cert.cfgLow [4, 8, 1, 1, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1).poly)
      1 128 75 0 (chunksLen [lg00TorsionCh_s8_11_1_1_0, lg00TorsionCh_s8_11_1_1_1,
        lg00TorsionCh_s8_11_1_1_2, lg00TorsionCh_s8_11_1_1_3]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s8_11_1_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 8, 1, 1, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1).poly)
      1 = some (chunksPart lg00Cert.weight 128 75 [lg00TorsionCh_s8_11_1_1_0,
        lg00TorsionCh_s8_11_1_1_1, lg00TorsionCh_s8_11_1_1_2, lg00TorsionCh_s8_11_1_1_3]) :=
  realPart_of_chunks lg00TorsionHd_s8_11_1_1 (ChunksOk.cons lg00TorsionCk_s8_11_1_1_0
    (ChunksOk.cons lg00TorsionCk_s8_11_1_1_1 (ChunksOk.cons lg00TorsionCk_s8_11_1_1_2
    (ChunksOk.cons lg00TorsionCk_s8_11_1_1_3 ChunksOk.nil))))

theorem lg00TorsionCv_s8_11_1_2 :
    coverOk lg00Cert.cfgLow [4, 8, 1, 1, 1] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s8_11_1_2_0 :
    groupOk lg00Cert.cfgLow [4, 8, 1, 1, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s8_11_1_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 8, 1, 1, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s8_11_1_3 :
    coverOk lg00Cert.cfgLow [4, 8, 1, 1, 1] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s8_11_1_3_0 :
    groupOk lg00Cert.cfgLow [4, 8, 1, 1, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s8_11_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 8, 1, 1, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)) 1 1).poly)
      ((modelMatrixEntry (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight lg00Cert.piEnc (2 + 2) 2
        lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 (modelMatAdd lg00Cert.weight
        lg00Cert.piEnc (2 + 2) 2 lg00TS5 lg00TS6))))) 1 1).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

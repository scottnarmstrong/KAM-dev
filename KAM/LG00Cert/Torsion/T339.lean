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
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.D9
public import KAM.LG00Cert.Torsion.T338

/-!
# LG00 Torsion stage, module 339 (generated)

Pieces: Cs6_21_0_1_3 (chunk), Cs6_21_0_1_4 (chunk), Cs6_21_0_1_5 (chunk), Hs6_21_0_1 (head),
  Rs6_21_0_1 (part), Cvs6_21_0_2 (decide), Gs6_21_0_2_0 (group), Rs6_21_0_2 (part), Cvs6_21_0_3
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s6_21_0_1_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 6, 2, 1, 0] 1 86 4500 lg00TorsionCh_s6_21_0_1_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s6_21_0_1_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 6, 2, 1, 0] 1 86 6000 lg00TorsionCh_s6_21_0_1_4 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s6_21_0_1_5 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 6, 2, 1, 0] 1 86 7500 lg00TorsionCh_s6_21_0_1_5 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s6_21_0_1 :
    partHeadOk lg00Cert.cfgLow [4, 6, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 1).poly)
      1 128 86 0 (chunksLen [lg00TorsionCh_s6_21_0_1_0, lg00TorsionCh_s6_21_0_1_1,
        lg00TorsionCh_s6_21_0_1_2, lg00TorsionCh_s6_21_0_1_3, lg00TorsionCh_s6_21_0_1_4,
        lg00TorsionCh_s6_21_0_1_5]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s6_21_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 1).poly)
      1 = some (chunksPart lg00Cert.weight 128 86 [lg00TorsionCh_s6_21_0_1_0,
        lg00TorsionCh_s6_21_0_1_1, lg00TorsionCh_s6_21_0_1_2, lg00TorsionCh_s6_21_0_1_3,
        lg00TorsionCh_s6_21_0_1_4, lg00TorsionCh_s6_21_0_1_5]) :=
  realPart_of_chunks lg00TorsionHd_s6_21_0_1 (ChunksOk.cons lg00TorsionCk_s6_21_0_1_0
    (ChunksOk.cons lg00TorsionCk_s6_21_0_1_1 (ChunksOk.cons lg00TorsionCk_s6_21_0_1_2
    (ChunksOk.cons lg00TorsionCk_s6_21_0_1_3 (ChunksOk.cons lg00TorsionCk_s6_21_0_1_4
    (ChunksOk.cons lg00TorsionCk_s6_21_0_1_5 ChunksOk.nil))))))

theorem lg00TorsionCv_s6_21_0_2 :
    coverOk lg00Cert.cfgLow [4, 6, 2, 1, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s6_21_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 6, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 1).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s6_21_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 2, 1, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s6_21_0_3 :
    coverOk lg00Cert.cfgLow [4, 6, 2, 1, 0] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

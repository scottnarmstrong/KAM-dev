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
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.D7
public import KAM.LG00Cert.Torsion.D8
public import KAM.LG00Cert.Torsion.D9
public import KAM.LG00Cert.Torsion.T314

/-!
# LG00 Torsion stage, module 315 (generated)

Pieces: Cs6_10_0_2_2 (chunk), Cs6_10_0_2_3 (chunk), Cs6_10_0_2_4 (chunk), Hs6_10_0_2 (head),
  Rs6_10_0_2 (part), Cvs6_10_0_3 (decide), Gs6_10_0_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s6_10_0_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 6, 1, 0, 0] 2 86 3000 lg00TorsionCh_s6_10_0_2_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s6_10_0_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 6, 1, 0, 0] 2 86 4500 lg00TorsionCh_s6_10_0_2_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s6_10_0_2_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 6, 1, 0, 0] 2 86 6000 lg00TorsionCh_s6_10_0_2_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s6_10_0_2 :
    partHeadOk lg00Cert.cfgLow [4, 6, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      2 128 86 0 (chunksLen [lg00TorsionCh_s6_10_0_2_0, lg00TorsionCh_s6_10_0_2_1,
        lg00TorsionCh_s6_10_0_2_2, lg00TorsionCh_s6_10_0_2_3, lg00TorsionCh_s6_10_0_2_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s6_10_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 6, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      2 = some (chunksPart lg00Cert.weight 128 86 [lg00TorsionCh_s6_10_0_2_0,
        lg00TorsionCh_s6_10_0_2_1, lg00TorsionCh_s6_10_0_2_2, lg00TorsionCh_s6_10_0_2_3,
        lg00TorsionCh_s6_10_0_2_4]) :=
  realPart_of_chunks lg00TorsionHd_s6_10_0_2 (ChunksOk.cons lg00TorsionCk_s6_10_0_2_0
    (ChunksOk.cons lg00TorsionCk_s6_10_0_2_1 (ChunksOk.cons lg00TorsionCk_s6_10_0_2_2
    (ChunksOk.cons lg00TorsionCk_s6_10_0_2_3 (ChunksOk.cons lg00TorsionCk_s6_10_0_2_4
    ChunksOk.nil)))))

theorem lg00TorsionCv_s6_10_0_3 :
    coverOk lg00Cert.cfgLow [4, 6, 1, 0, 0] 3 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s6_10_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 6, 1, 0, 0]
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (modelMatNeg 2 2 lg00TS4) 0 0).poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert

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
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.T167

/-!
# LG00 Torsion stage, module 168 (generated)

Pieces: Cs2_10_2_3_2 (chunk), Cs2_10_2_3_3 (chunk), Cs2_10_2_3_4 (chunk), Hs2_10_2_3 (head),
  Rs2_10_2_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s2_10_2_3_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 0, 2] 3 84 3000 lg00TorsionCh_s2_10_2_3_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s2_10_2_3_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 0, 2] 3 84 4500 lg00TorsionCh_s2_10_2_3_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s2_10_2_3_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 0, 2] 3 84 6000 lg00TorsionCh_s2_10_2_3_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s2_10_2_3 :
    partHeadOk lg00Cert.cfgLow [4, 2, 1, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 0).poly)
      3 128 84 0 (chunksLen [lg00TorsionCh_s2_10_2_3_0, lg00TorsionCh_s2_10_2_3_1,
        lg00TorsionCh_s2_10_2_3_2, lg00TorsionCh_s2_10_2_3_3, lg00TorsionCh_s2_10_2_3_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s2_10_2_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 2, 1, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 0).poly)
      3 = some (chunksPart lg00Cert.weight 128 84 [lg00TorsionCh_s2_10_2_3_0,
        lg00TorsionCh_s2_10_2_3_1, lg00TorsionCh_s2_10_2_3_2, lg00TorsionCh_s2_10_2_3_3,
        lg00TorsionCh_s2_10_2_3_4]) :=
  realPart_of_chunks lg00TorsionHd_s2_10_2_3 (ChunksOk.cons lg00TorsionCk_s2_10_2_3_0
    (ChunksOk.cons lg00TorsionCk_s2_10_2_3_1 (ChunksOk.cons lg00TorsionCk_s2_10_2_3_2
    (ChunksOk.cons lg00TorsionCk_s2_10_2_3_3 (ChunksOk.cons lg00TorsionCk_s2_10_2_3_4
    ChunksOk.nil)))))

end KAM.LG00Cert

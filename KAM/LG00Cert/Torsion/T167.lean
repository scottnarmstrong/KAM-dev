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

/-!
# LG00 Torsion stage, module 167 (generated)

Pieces: Gs2_10_2_3_1 (group), Gs2_10_2_3_2 (group), Cs2_10_2_3_0 (chunk), Cs2_10_2_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s2_10_2_3_1 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 0).poly)
      3 [1] = true := by
  decide +kernel

theorem lg00TorsionPg_s2_10_2_3_2 :
    groupOk lg00Cert.cfgLow [4, 2, 1, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkModels 2 lg00Cert.emb lg00Cert.weight
        lg00Cert.piEnc)) 1 2).poly)
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 2 0).poly)
      3 [2] = true := by
  decide +kernel

theorem lg00TorsionCk_s2_10_2_3_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 0, 2] 3 84 0 lg00TorsionCh_s2_10_2_3_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s2_10_2_3_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 2, 1, 0, 2] 3 84 1500 lg00TorsionCh_s2_10_2_3_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

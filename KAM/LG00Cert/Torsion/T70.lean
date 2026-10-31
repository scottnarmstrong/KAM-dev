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
public import KAM.LG00Cert.Torsion.D2

/-!
# LG00 Torsion stage, module 70 (generated)

Pieces: Gs1_00_2_2_1 (group), Gs1_00_2_2_2 (group), Cs1_00_2_2_0 (chunk), Cs1_00_2_2_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s1_00_2_2_1 :
    groupOk lg00Cert.cfgLow [4, 1, 0, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox
        lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) 0 2).poly)
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      2 [1] = true := by
  decide +kernel

theorem lg00TorsionPg_s1_00_2_2_2 :
    groupOk lg00Cert.cfgLow [4, 1, 0, 0, 2]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox
        lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) 0 2).poly)
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 2 0).poly)
      2 [2] = true := by
  decide +kernel

theorem lg00TorsionCk_s1_00_2_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 1, 0, 0, 2] 2 84 0 lg00TorsionCh_s1_00_2_2_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s1_00_2_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 1, 0, 0, 2] 2 84 1500 lg00TorsionCh_s1_00_2_2_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

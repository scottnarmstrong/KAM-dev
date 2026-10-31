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

/-!
# LG00 Torsion stage, module 265 (generated)

Pieces: Gs5_11_0_3_0 (group), Gs5_11_0_3_1 (group), Cs5_11_0_3_0 (chunk), Cs5_11_0_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionPg_s5_11_0_3_0 :
    groupOk lg00Cert.cfgLow [4, 5, 1, 1, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_11_0_3_1 :
    groupOk lg00Cert.cfgLow [4, 5, 1, 1, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 1).poly)
      3 [1] = true := by
  decide +kernel

theorem lg00TorsionCk_s5_11_0_3_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 5, 1, 1, 0] 3 71 0 lg00TorsionCh_s5_11_0_3_0 = true
    := by
  decide +kernel

theorem lg00TorsionCk_s5_11_0_3_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 5, 1, 1, 0] 3 71 1500 lg00TorsionCh_s5_11_0_3_1 =
      true := by
  decide +kernel

end KAM.LG00Cert

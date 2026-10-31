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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.D14
public import KAM.LG00Cert.Low.D15
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 908 (generated)

Pieces: Gx503_1_3_2 (group), Cx503_1_3_0 (chunk), Cx503_1_3_1 (chunk), Cx503_1_3_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_x503_1_3_2 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 6)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, 1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP6.negP)
      3 [2] = true := by
  decide +kernel

theorem lg00LowCk_x503_1_3_0 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 6)) lg00Cert.weight [1, 1]
      3 98 0 lg00LowCh_x503_1_3_0 = true := by
  decide +kernel

theorem lg00LowCk_x503_1_3_1 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 6)) lg00Cert.weight [1, 1]
      3 98 1500 lg00LowCh_x503_1_3_1 = true := by
  decide +kernel

theorem lg00LowCk_x503_1_3_2 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 6)) lg00Cert.weight [1, 1]
      3 98 3000 lg00LowCh_x503_1_3_2 = true := by
  decide +kernel

end KAM.LG00Cert

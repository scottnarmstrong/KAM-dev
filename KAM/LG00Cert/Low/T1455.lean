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
public import KAM.LG00Cert.Low.D20
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1455 (generated)

Pieces: Gx930_0_3_1 (group), Gx930_0_3_2 (group), Cx930_0_3_0 (chunk), Cx930_0_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_x930_0_3_1 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP17.negP)
      3 [1] = true := by
  decide +kernel

theorem lg00LowPg_x930_0_3_2 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP17.negP)
      3 [2] = true := by
  decide +kernel

theorem lg00LowCk_x930_0_3_0 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) lg00Cert.weight [1, 0]
      3 102 0 lg00LowCh_x930_0_3_0 = true := by
  decide +kernel

theorem lg00LowCk_x930_0_3_1 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) lg00Cert.weight [1, 0]
      3 102 1500 lg00LowCh_x930_0_3_1 = true := by
  decide +kernel

end KAM.LG00Cert

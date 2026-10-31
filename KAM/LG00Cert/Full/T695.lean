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
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Full.D18
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 695 (generated)

Pieces: Gx441_0_3_1 (group), Gx441_0_3_2 (group), Cx441_0_3_0 (chunk), Cx441_0_3_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_x441_0_3_1 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, 5])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP8.negP)
      3 [1] = true := by
  decide +kernel

theorem lg00FullPg_x441_0_3_2 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, 5])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP8.negP)
      3 [2] = true := by
  decide +kernel

theorem lg00FullCk_x441_0_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) lg00Cert.weight [1, 0]
      3 105 0 lg00FullCh_x441_0_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x441_0_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) lg00Cert.weight [1, 0]
      3 105 1500 lg00FullCh_x441_0_3_1 = true := by
  decide +kernel

end KAM.LG00Cert

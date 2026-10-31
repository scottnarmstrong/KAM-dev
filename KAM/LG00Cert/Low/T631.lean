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
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 631 (generated)

Pieces: S387 (segment), Cvx388_0_0 (decide), Gx388_0_0_0 (group), Rx388_0_0 (part), Cvx388_0_1
  (decide), Gx388_0_1_0 (group), Rx388_0_1 (part), Cvx388_0_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_387 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 387 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_x388_0_0 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1, 0] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00LowPg_x388_0_0_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP20.negP)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_x388_0_0 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP20.negP)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_x388_0_1 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1, 0] 1 [[0]] = true
    := by
  decide +kernel

theorem lg00LowPg_x388_0_1_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP20.negP)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_x388_0_1 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP20.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_x388_0_2 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1, 0] 2 [[0]] = true
    := by
  decide +kernel

end KAM.LG00Cert

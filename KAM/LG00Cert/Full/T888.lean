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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 888 (generated)

Pieces: Rx567_0_1 (part), Cvx567_0_2 (decide), Gx567_0_2_0 (group), Rx567_0_2 (part), Cvx567_0_3
  (decide), Gx567_0_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_x567_0_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP17.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x567_0_2 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x567_0_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP17.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x567_0_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP17.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x567_0_3 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0] 3 [[0], [1],
      [2]] = true := by
  decide +kernel

theorem lg00FullPg_x567_0_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP17.negP)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert

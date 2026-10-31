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
public import KAM.LG00Cert.Full.D7
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 131 (generated)

Pieces: Rx140_0_1 (part), Cvx140_0_2 (decide), Gx140_0_2_0 (group), Rx140_0_2 (part), Cvx140_0_3
  (decide), Gx140_0_3_0 (group), Cx140_0_3_0 (chunk), Cx140_0_3_1 (chunk), Cx140_0_3_2 (chunk),
  Cx140_0_3_3 (chunk), Cx140_0_3_4 (chunk), Cx140_0_3_5 (chunk), Cx140_0_3_6 (chunk), Hx140_0_3
  (head), Rx140_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_x140_0_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP9.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x140_0_2 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 0] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x140_0_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP9.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x140_0_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP9.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x140_0_3 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 0] 3 [[0, 1, 2]] =
      true := by
  decide +kernel

theorem lg00FullPg_x140_0_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP9.negP)
      3 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 0 lg00FullCh_x140_0_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 1500 lg00FullCh_x140_0_3_1 = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 3000 lg00FullCh_x140_0_3_2 = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 4500 lg00FullCh_x140_0_3_3 = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 6000 lg00FullCh_x140_0_3_4 = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 7500 lg00FullCh_x140_0_3_5 = true := by
  decide +kernel

theorem lg00FullCk_x140_0_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 0]
      3 103 9000 lg00FullCh_x140_0_3_6 = true := by
  decide +kernel

theorem lg00FullHd_x140_0_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP9.negP)
      3 128 103 9856 (chunksLen [lg00FullCh_x140_0_3_0, lg00FullCh_x140_0_3_1,
        lg00FullCh_x140_0_3_2, lg00FullCh_x140_0_3_3, lg00FullCh_x140_0_3_4, lg00FullCh_x140_0_3_5,
        lg00FullCh_x140_0_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x140_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP9.negP)
      3 = some (chunksPart lg00Cert.weight 128 103 [lg00FullCh_x140_0_3_0, lg00FullCh_x140_0_3_1,
        lg00FullCh_x140_0_3_2, lg00FullCh_x140_0_3_3, lg00FullCh_x140_0_3_4, lg00FullCh_x140_0_3_5,
        lg00FullCh_x140_0_3_6]) :=
  realPart_of_chunks lg00FullHd_x140_0_3 (ChunksOk.cons lg00FullCk_x140_0_3_0 (ChunksOk.cons
    lg00FullCk_x140_0_3_1 (ChunksOk.cons lg00FullCk_x140_0_3_2 (ChunksOk.cons lg00FullCk_x140_0_3_3
    (ChunksOk.cons lg00FullCk_x140_0_3_4 (ChunksOk.cons lg00FullCk_x140_0_3_5 (ChunksOk.cons
    lg00FullCk_x140_0_3_6 ChunksOk.nil)))))))

end KAM.LG00Cert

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
public import KAM.LG00Cert.Low.D23
public import KAM.LG00Cert.Low.D24
public import KAM.LG00Cert.Low.T1657
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1658 (generated)

Pieces: Cx1061_1_3_3 (chunk), Cx1061_1_3_4 (chunk), Cx1061_1_3_5 (chunk), Cx1061_1_3_6 (chunk),
  Hx1061_1_3 (head), Rx1061_1_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_x1061_1_3_3 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 22)) lg00Cert.weight [1, 1]
      3 99 4500 lg00LowCh_x1061_1_3_3 = true := by
  decide +kernel

theorem lg00LowCk_x1061_1_3_4 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 22)) lg00Cert.weight [1, 1]
      3 99 6000 lg00LowCh_x1061_1_3_4 = true := by
  decide +kernel

theorem lg00LowCk_x1061_1_3_5 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 22)) lg00Cert.weight [1, 1]
      3 99 7500 lg00LowCh_x1061_1_3_5 = true := by
  decide +kernel

theorem lg00LowCk_x1061_1_3_6 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 22)) lg00Cert.weight [1, 1]
      3 99 9000 lg00LowCh_x1061_1_3_6 = true := by
  decide +kernel

theorem lg00LowHd_x1061_1_3 :
    partHeadOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 22)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, 1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP22.negP)
      3 128 99 108 (chunksLen [lg00LowCh_x1061_1_3_0, lg00LowCh_x1061_1_3_1, lg00LowCh_x1061_1_3_2,
        lg00LowCh_x1061_1_3_3, lg00LowCh_x1061_1_3_4, lg00LowCh_x1061_1_3_5,
        lg00LowCh_x1061_1_3_6]) = true := by
  decide +kernel

theorem lg00LowPrt_x1061_1_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 22)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, 1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP22.negP)
      3 = some (chunksPart lg00Cert.weight 128 99 [lg00LowCh_x1061_1_3_0, lg00LowCh_x1061_1_3_1,
        lg00LowCh_x1061_1_3_2, lg00LowCh_x1061_1_3_3, lg00LowCh_x1061_1_3_4, lg00LowCh_x1061_1_3_5,
        lg00LowCh_x1061_1_3_6]) :=
  realPart_of_chunks lg00LowHd_x1061_1_3 (ChunksOk.cons lg00LowCk_x1061_1_3_0 (ChunksOk.cons
    lg00LowCk_x1061_1_3_1 (ChunksOk.cons lg00LowCk_x1061_1_3_2 (ChunksOk.cons lg00LowCk_x1061_1_3_3
    (ChunksOk.cons lg00LowCk_x1061_1_3_4 (ChunksOk.cons lg00LowCk_x1061_1_3_5 (ChunksOk.cons
    lg00LowCk_x1061_1_3_6 ChunksOk.nil)))))))

end KAM.LG00Cert

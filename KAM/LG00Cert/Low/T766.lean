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
public import KAM.LG00Cert.Low.D11
public import KAM.LG00Cert.Low.T765
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 766 (generated)

Pieces: Cx449_0_3_2 (chunk), Cx449_0_3_3 (chunk), Cx449_0_3_4 (chunk), Cx449_0_3_5 (chunk),
  Hx449_0_3 (head), Rx449_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_x449_0_3_2 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) lg00Cert.weight [1, 0]
      3 94 3000 lg00LowCh_x449_0_3_2 = true := by
  decide +kernel

theorem lg00LowCk_x449_0_3_3 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) lg00Cert.weight [1, 0]
      3 94 4500 lg00LowCh_x449_0_3_3 = true := by
  decide +kernel

theorem lg00LowCk_x449_0_3_4 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) lg00Cert.weight [1, 0]
      3 94 6000 lg00LowCh_x449_0_3_4 = true := by
  decide +kernel

theorem lg00LowCk_x449_0_3_5 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) lg00Cert.weight [1, 0]
      3 94 7500 lg00LowCh_x449_0_3_5 = true := by
  decide +kernel

theorem lg00LowHd_x449_0_3 :
    partHeadOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [6, 0])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP23.negP)
      3 128 94 8315 (chunksLen [lg00LowCh_x449_0_3_0, lg00LowCh_x449_0_3_1, lg00LowCh_x449_0_3_2,
        lg00LowCh_x449_0_3_3, lg00LowCh_x449_0_3_4, lg00LowCh_x449_0_3_5]) = true := by
  decide +kernel

theorem lg00LowPrt_x449_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [6, 0])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP23.negP)
      3 = some (chunksPart lg00Cert.weight 128 94 [lg00LowCh_x449_0_3_0, lg00LowCh_x449_0_3_1,
        lg00LowCh_x449_0_3_2, lg00LowCh_x449_0_3_3, lg00LowCh_x449_0_3_4, lg00LowCh_x449_0_3_5]) :=
  realPart_of_chunks lg00LowHd_x449_0_3 (ChunksOk.cons lg00LowCk_x449_0_3_0 (ChunksOk.cons
    lg00LowCk_x449_0_3_1 (ChunksOk.cons lg00LowCk_x449_0_3_2 (ChunksOk.cons lg00LowCk_x449_0_3_3
    (ChunksOk.cons lg00LowCk_x449_0_3_4 (ChunksOk.cons lg00LowCk_x449_0_3_5 ChunksOk.nil))))))

end KAM.LG00Cert

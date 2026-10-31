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
public import KAM.LG00Cert.Low.D2
public import KAM.LG00Cert.Low.T146
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 147 (generated)

Pieces: Cx78_0_3_2 (chunk), Cx78_0_3_3 (chunk), Cx78_0_3_4 (chunk), Cx78_0_3_5 (chunk), Hx78_0_3
  (head), Rx78_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_x78_0_3_2 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 11)) lg00Cert.weight [1, 0]
      3 91 3000 lg00LowCh_x78_0_3_2 = true := by
  decide +kernel

theorem lg00LowCk_x78_0_3_3 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 11)) lg00Cert.weight [1, 0]
      3 91 4500 lg00LowCh_x78_0_3_3 = true := by
  decide +kernel

theorem lg00LowCk_x78_0_3_4 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 11)) lg00Cert.weight [1, 0]
      3 91 6000 lg00LowCh_x78_0_3_4 = true := by
  decide +kernel

theorem lg00LowCk_x78_0_3_5 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 11)) lg00Cert.weight [1, 0]
      3 91 7500 lg00LowCh_x78_0_3_5 = true := by
  decide +kernel

theorem lg00LowHd_x78_0_3 :
    partHeadOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 11)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 0])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP11.negP)
      3 128 91 7953 (chunksLen [lg00LowCh_x78_0_3_0, lg00LowCh_x78_0_3_1, lg00LowCh_x78_0_3_2,
        lg00LowCh_x78_0_3_3, lg00LowCh_x78_0_3_4, lg00LowCh_x78_0_3_5]) = true := by
  decide +kernel

theorem lg00LowPrt_x78_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 11)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 0])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP11.negP)
      3 = some (chunksPart lg00Cert.weight 128 91 [lg00LowCh_x78_0_3_0, lg00LowCh_x78_0_3_1,
        lg00LowCh_x78_0_3_2, lg00LowCh_x78_0_3_3, lg00LowCh_x78_0_3_4, lg00LowCh_x78_0_3_5]) :=
  realPart_of_chunks lg00LowHd_x78_0_3 (ChunksOk.cons lg00LowCk_x78_0_3_0 (ChunksOk.cons
    lg00LowCk_x78_0_3_1 (ChunksOk.cons lg00LowCk_x78_0_3_2 (ChunksOk.cons lg00LowCk_x78_0_3_3
    (ChunksOk.cons lg00LowCk_x78_0_3_4 (ChunksOk.cons lg00LowCk_x78_0_3_5 ChunksOk.nil))))))

end KAM.LG00Cert

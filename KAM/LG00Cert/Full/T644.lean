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
public import KAM.LG00Cert.Full.D17
public import KAM.LG00Cert.Full.T642
public import KAM.LG00Cert.Full.T643
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 644 (generated)

Pieces: Cx396_0_3_6 (chunk), Hx396_0_3 (head), Rx396_0_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_x396_0_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 3)) lg00Cert.weight [1, 0]
      3 104 9000 lg00FullCh_x396_0_3_6 = true := by
  decide +kernel

theorem lg00FullHd_x396_0_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 3)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -5])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP3.negP)
      3 128 104 10057 (chunksLen [lg00FullCh_x396_0_3_0, lg00FullCh_x396_0_3_1,
        lg00FullCh_x396_0_3_2, lg00FullCh_x396_0_3_3, lg00FullCh_x396_0_3_4, lg00FullCh_x396_0_3_5,
        lg00FullCh_x396_0_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x396_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 3)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -5])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP3.negP)
      3 = some (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x396_0_3_0, lg00FullCh_x396_0_3_1,
        lg00FullCh_x396_0_3_2, lg00FullCh_x396_0_3_3, lg00FullCh_x396_0_3_4, lg00FullCh_x396_0_3_5,
        lg00FullCh_x396_0_3_6]) :=
  realPart_of_chunks lg00FullHd_x396_0_3 (ChunksOk.cons lg00FullCk_x396_0_3_0 (ChunksOk.cons
    lg00FullCk_x396_0_3_1 (ChunksOk.cons lg00FullCk_x396_0_3_2 (ChunksOk.cons lg00FullCk_x396_0_3_3
    (ChunksOk.cons lg00FullCk_x396_0_3_4 (ChunksOk.cons lg00FullCk_x396_0_3_5 (ChunksOk.cons
    lg00FullCk_x396_0_3_6 ChunksOk.nil)))))))

end KAM.LG00Cert

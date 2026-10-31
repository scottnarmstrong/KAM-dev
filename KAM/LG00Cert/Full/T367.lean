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
public import KAM.LG00Cert.Full.D10
public import KAM.LG00Cert.Full.D11
public import KAM.LG00Cert.Full.T366
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 367 (generated)

Pieces: Cx249_1_3_3 (chunk), Cx249_1_3_4 (chunk), Cx249_1_3_5 (chunk), Cx249_1_3_6 (chunk),
  Hx249_1_3 (head), Rx249_1_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_x249_1_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 4500 lg00FullCh_x249_1_3_3 = true := by
  decide +kernel

theorem lg00FullCk_x249_1_3_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 6000 lg00FullCh_x249_1_3_4 = true := by
  decide +kernel

theorem lg00FullCk_x249_1_3_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 7500 lg00FullCh_x249_1_3_5 = true := by
  decide +kernel

theorem lg00FullCk_x249_1_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 9000 lg00FullCh_x249_1_3_6 = true := by
  decide +kernel

theorem lg00FullHd_x249_1_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, -2])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP18.negP)
      3 128 99 9570 (chunksLen [lg00FullCh_x249_1_3_0, lg00FullCh_x249_1_3_1,
        lg00FullCh_x249_1_3_2, lg00FullCh_x249_1_3_3, lg00FullCh_x249_1_3_4, lg00FullCh_x249_1_3_5,
        lg00FullCh_x249_1_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x249_1_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, -2])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP18.negP)
      3 = some (chunksPart lg00Cert.weight 128 99 [lg00FullCh_x249_1_3_0, lg00FullCh_x249_1_3_1,
        lg00FullCh_x249_1_3_2, lg00FullCh_x249_1_3_3, lg00FullCh_x249_1_3_4, lg00FullCh_x249_1_3_5,
        lg00FullCh_x249_1_3_6]) :=
  realPart_of_chunks lg00FullHd_x249_1_3 (ChunksOk.cons lg00FullCk_x249_1_3_0 (ChunksOk.cons
    lg00FullCk_x249_1_3_1 (ChunksOk.cons lg00FullCk_x249_1_3_2 (ChunksOk.cons lg00FullCk_x249_1_3_3
    (ChunksOk.cons lg00FullCk_x249_1_3_4 (ChunksOk.cons lg00FullCk_x249_1_3_5 (ChunksOk.cons
    lg00FullCk_x249_1_3_6 ChunksOk.nil)))))))

end KAM.LG00Cert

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
public import KAM.LG00Cert.Full.D8
public import KAM.LG00Cert.Full.T175
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 176 (generated)

Pieces: Cp186_2_1 (chunk), Cp186_2_2 (chunk), Cp186_2_3 (chunk), Cp186_2_4 (chunk), Cp186_2_5
  (chunk), Cp186_2_6 (chunk), Cp186_2_7 (chunk), Cp186_2_8 (chunk), Hp186_2 (head), Rp186_2 (part),
  Cvp186_3 (decide), Gp186_3_0 (group), Rp186_3 (part), Sv186 (decide), S186 (segment), Cvp187_0
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p186_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 1500 lg00FullCh_p186_2_1 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 3000 lg00FullCh_p186_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 4500 lg00FullCh_p186_2_3 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 6000 lg00FullCh_p186_2_4 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 7500 lg00FullCh_p186_2_5 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 9000 lg00FullCh_p186_2_6 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 10500 lg00FullCh_p186_2_7 = true := by
  decide +kernel

theorem lg00FullCk_p186_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 12000 lg00FullCh_p186_2_8 = true := by
  decide +kernel

theorem lg00FullHd_p186_2 :
    partHeadOk lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      2 128 115 0 (chunksLen [lg00FullCh_p186_2_0, lg00FullCh_p186_2_1, lg00FullCh_p186_2_2,
        lg00FullCh_p186_2_3, lg00FullCh_p186_2_4, lg00FullCh_p186_2_5, lg00FullCh_p186_2_6,
        lg00FullCh_p186_2_7, lg00FullCh_p186_2_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p186_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 115 [lg00FullCh_p186_2_0, lg00FullCh_p186_2_1,
        lg00FullCh_p186_2_2, lg00FullCh_p186_2_3, lg00FullCh_p186_2_4, lg00FullCh_p186_2_5,
        lg00FullCh_p186_2_6, lg00FullCh_p186_2_7, lg00FullCh_p186_2_8]) :=
  realPart_of_chunks lg00FullHd_p186_2 (ChunksOk.cons lg00FullCk_p186_2_0 (ChunksOk.cons
    lg00FullCk_p186_2_1 (ChunksOk.cons lg00FullCk_p186_2_2 (ChunksOk.cons lg00FullCk_p186_2_3
    (ChunksOk.cons lg00FullCk_p186_2_4 (ChunksOk.cons lg00FullCk_p186_2_5 (ChunksOk.cons
    lg00FullCk_p186_2_6 (ChunksOk.cons lg00FullCk_p186_2_7 (ChunksOk.cons lg00FullCk_p186_2_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p186_3 :
    coverOk lg00Cert.cfgFull [0, 1501] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p186_3_0 :
    groupOk lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p186_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_186 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 186 849 1486 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 115 [lg00FullCh_p186_2_0, lg00FullCh_p186_2_1,
      lg00FullCh_p186_2_2, lg00FullCh_p186_2_3, lg00FullCh_p186_2_4, lg00FullCh_p186_2_5,
      lg00FullCh_p186_2_6, lg00FullCh_p186_2_7, lg00FullCh_p186_2_8]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_186 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 186 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 186)
    (a := 849) (b := 1486) (len := 1501)
    (G := ![[[0]], [[0]], [[0, 1, 2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 115 [lg00FullCh_p186_2_0,
      lg00FullCh_p186_2_1, lg00FullCh_p186_2_2, lg00FullCh_p186_2_3, lg00FullCh_p186_2_4,
      lg00FullCh_p186_2_5, lg00FullCh_p186_2_6, lg00FullCh_p186_2_7, lg00FullCh_p186_2_8]), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p186_0 lg00FullCv_p186_1 lg00FullCv_p186_2 lg00FullCv_p186_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p186_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p186_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p186_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p186_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p186_0 lg00FullPrt_p186_1 lg00FullPrt_p186_2 lg00FullPrt_p186_3)
    lg00FullSv_186

theorem lg00FullCv_p187_0 :
    coverOk lg00Cert.cfgFull [0, 1502] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

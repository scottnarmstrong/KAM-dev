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
public import KAM.LG00Cert.Full.D0
public import KAM.LG00Cert.Full.T9
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 10 (generated)

Pieces: Cp8_2_6 (chunk), Hp8_2 (head), Rp8_2 (part), Cvp8_3 (decide), Gp8_3_0 (group), Rp8_3
  (part), Sv8 (decide), S8 (segment), S9 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p8_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 9000 lg00FullCh_p8_2_6 = true := by
  decide +kernel

theorem lg00FullHd_p8_2 :
    partHeadOk lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      2 128 102 10179 (chunksLen [lg00FullCh_p8_2_0, lg00FullCh_p8_2_1, lg00FullCh_p8_2_2,
        lg00FullCh_p8_2_3, lg00FullCh_p8_2_4, lg00FullCh_p8_2_5, lg00FullCh_p8_2_6]) = true := by
  decide +kernel

theorem lg00FullPrt_p8_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 102 [lg00FullCh_p8_2_0, lg00FullCh_p8_2_1,
        lg00FullCh_p8_2_2, lg00FullCh_p8_2_3, lg00FullCh_p8_2_4, lg00FullCh_p8_2_5,
        lg00FullCh_p8_2_6]) :=
  realPart_of_chunks lg00FullHd_p8_2 (ChunksOk.cons lg00FullCk_p8_2_0 (ChunksOk.cons
    lg00FullCk_p8_2_1 (ChunksOk.cons lg00FullCk_p8_2_2 (ChunksOk.cons lg00FullCk_p8_2_3
    (ChunksOk.cons lg00FullCk_p8_2_4 (ChunksOk.cons lg00FullCk_p8_2_5 (ChunksOk.cons
    lg00FullCk_p8_2_6 ChunksOk.nil)))))))

theorem lg00FullCv_p8_3 :
    coverOk lg00Cert.cfgFull [0, 46] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p8_3_0 :
    groupOk lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p8_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_8 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 8 9 41 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 102 [lg00FullCh_p8_2_0, lg00FullCh_p8_2_1,
      lg00FullCh_p8_2_2, lg00FullCh_p8_2_3, lg00FullCh_p8_2_4, lg00FullCh_p8_2_5,
      lg00FullCh_p8_2_6]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_8 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 8 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 8)
    (a := 9) (b := 41) (len := 46)
    (G := ![[[0]], [[0]], [[0, 1, 2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 102 [lg00FullCh_p8_2_0,
      lg00FullCh_p8_2_1, lg00FullCh_p8_2_2, lg00FullCh_p8_2_3, lg00FullCh_p8_2_4,
      lg00FullCh_p8_2_5, lg00FullCh_p8_2_6]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p8_0 lg00FullCv_p8_1 lg00FullCv_p8_2 lg00FullCv_p8_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p8_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p8_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p8_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p8_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p8_0 lg00FullPrt_p8_1 lg00FullPrt_p8_2 lg00FullPrt_p8_3)
    lg00FullSv_8

theorem lg00SegFull_9 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 9 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert

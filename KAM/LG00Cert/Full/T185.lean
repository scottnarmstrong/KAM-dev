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
public import KAM.LG00Cert.Full.D9
public import KAM.LG00Cert.Full.T183
public import KAM.LG00Cert.Full.T184
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 185 (generated)

Pieces: Gp194_3_0 (group), Rp194_3 (part), Sv194 (decide), S194 (segment), S195 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p194_3_0 :
    groupOk lg00Cert.cfgFull [0, 1650]
      ((lg00CkptFull.slotPair lg00Cert.weight 1648).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1646).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p194_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1650]
      ((lg00CkptFull.slotPair lg00Cert.weight 1648).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1646).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_194 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 194 1648 1646
      ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p194_0_0, lg00FullCh_p194_0_1,
      lg00FullCh_p194_0_2, lg00FullCh_p194_0_3, lg00FullCh_p194_0_4, lg00FullCh_p194_0_5]), ([],
      0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_194 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 194 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 194)
    (a := 1648) (b := 1646) (len := 1650)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p194_0_0, lg00FullCh_p194_0_1,
      lg00FullCh_p194_0_2, lg00FullCh_p194_0_3, lg00FullCh_p194_0_4, lg00FullCh_p194_0_5]), ([],
      0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p194_0 lg00FullCv_p194_1 lg00FullCv_p194_2 lg00FullCv_p194_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p194_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p194_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p194_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p194_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p194_0 lg00FullPrt_p194_1 lg00FullPrt_p194_2 lg00FullPrt_p194_3)
    lg00FullSv_194

theorem lg00SegFull_195 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 195 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert

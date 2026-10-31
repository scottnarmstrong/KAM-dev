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
public import KAM.LG00Cert.Full.D16
public import KAM.LG00Cert.Full.D17
public import KAM.LG00Cert.Full.T617
public import KAM.LG00Cert.Full.T618
public import KAM.LG00Cert.Full.T619
public import KAM.LG00Cert.Full.T621
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 622 (generated)

Pieces: Rp386_3 (part), Sv386 (decide), S386 (segment), Cvp387_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p386_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_386 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 386 3087 3602
      ![(chunksPart lg00Cert.weight 128 105 [lg00FullCh_p386_0_0, lg00FullCh_p386_0_1,
      lg00FullCh_p386_0_2, lg00FullCh_p386_0_3, lg00FullCh_p386_0_4, lg00FullCh_p386_0_5,
      lg00FullCh_p386_0_6, lg00FullCh_p386_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_386 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 386 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 386)
    (a := 3087) (b := 3602) (len := 3617)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 105 [lg00FullCh_p386_0_0, lg00FullCh_p386_0_1,
      lg00FullCh_p386_0_2, lg00FullCh_p386_0_3, lg00FullCh_p386_0_4, lg00FullCh_p386_0_5,
      lg00FullCh_p386_0_6, lg00FullCh_p386_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p386_0 lg00FullCv_p386_1 lg00FullCv_p386_2 lg00FullCv_p386_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p386_0_0 (AllP.cons lg00FullPg_p386_0_1 (AllP.cons
      lg00FullPg_p386_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p386_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p386_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p386_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p386_0 lg00FullPrt_p386_1 lg00FullPrt_p386_2 lg00FullPrt_p386_3)
    lg00FullSv_386

theorem lg00FullCv_p387_0 :
    coverOk lg00Cert.cfgFull [0, 3618] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert

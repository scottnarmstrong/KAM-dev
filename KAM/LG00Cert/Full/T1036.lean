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
public import KAM.LG00Cert.Full.D24
public import KAM.LG00Cert.Full.D25
public import KAM.LG00Cert.Full.T1031
public import KAM.LG00Cert.Full.T1032
public import KAM.LG00Cert.Full.T1033
public import KAM.LG00Cert.Full.T1035
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1036 (generated)

Pieces: Rp649_3 (part), Sv649 (decide), S649 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p649_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7161]
      ((lg00CkptFull.slotPair lg00Cert.weight 6353).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7143).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_649 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 649 6353 7143
      ![(chunksPart lg00Cert.weight 128 104 [lg00FullCh_p649_0_0, lg00FullCh_p649_0_1,
      lg00FullCh_p649_0_2, lg00FullCh_p649_0_3, lg00FullCh_p649_0_4, lg00FullCh_p649_0_5,
      lg00FullCh_p649_0_6, lg00FullCh_p649_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_649 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 649 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 649)
    (a := 6353) (b := 7143) (len := 7161)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 104 [lg00FullCh_p649_0_0, lg00FullCh_p649_0_1,
      lg00FullCh_p649_0_2, lg00FullCh_p649_0_3, lg00FullCh_p649_0_4, lg00FullCh_p649_0_5,
      lg00FullCh_p649_0_6, lg00FullCh_p649_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p649_0 lg00FullCv_p649_1 lg00FullCv_p649_2 lg00FullCv_p649_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p649_0_0 (AllP.cons lg00FullPg_p649_0_1 (AllP.cons
      lg00FullPg_p649_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p649_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p649_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p649_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p649_0 lg00FullPrt_p649_1 lg00FullPrt_p649_2 lg00FullPrt_p649_3)
    lg00FullSv_649

end KAM.LG00Cert

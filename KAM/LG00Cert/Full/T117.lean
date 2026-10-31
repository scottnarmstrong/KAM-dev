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
public import KAM.LG00Cert.Full.D6
public import KAM.LG00Cert.Full.T115
public import KAM.LG00Cert.Full.T116
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 117 (generated)

Pieces: Gp121_3_0 (group), Rp121_3 (part), Sv121 (decide), S121 (segment), S122 (segment), S123
  (segment), Cvp124_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p121_3_0 :
    groupOk lg00Cert.cfgFull [0, 842]
      ((lg00CkptFull.slotPair lg00Cert.weight 840).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 838).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p121_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 842]
      ((lg00CkptFull.slotPair lg00Cert.weight 840).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 838).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_121 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 121 840 838
      ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p121_0_0, lg00FullCh_p121_0_1,
      lg00FullCh_p121_0_2, lg00FullCh_p121_0_3, lg00FullCh_p121_0_4, lg00FullCh_p121_0_5]), ([],
      0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_121 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 121 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 121)
    (a := 840) (b := 838) (len := 842)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p121_0_0, lg00FullCh_p121_0_1,
      lg00FullCh_p121_0_2, lg00FullCh_p121_0_3, lg00FullCh_p121_0_4, lg00FullCh_p121_0_5]), ([],
      0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p121_0 lg00FullCv_p121_1 lg00FullCv_p121_2 lg00FullCv_p121_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p121_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p121_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p121_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p121_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p121_0 lg00FullPrt_p121_1 lg00FullPrt_p121_2 lg00FullPrt_p121_3)
    lg00FullSv_121

theorem lg00SegFull_122 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 122 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00SegFull_123 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 123 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00FullCv_p124_0 :
    coverOk lg00Cert.cfgFull [0, 849] 0 [[0, 1, 2]] = true := by
  decide +kernel

end KAM.LG00Cert

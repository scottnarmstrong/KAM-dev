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
public import KAM.LG00Cert.Low.D16
public import KAM.LG00Cert.Low.T1019
public import KAM.LG00Cert.Low.T1020
public import KAM.LG00Cert.Low.T1021
public import KAM.LG00Cert.Low.T1022
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1023 (generated)

Pieces: Rp592_3 (part), Sv592 (decide), S592 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p592_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_592 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 592 3087 3604 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 85 [lg00LowCh_p592_2_0, lg00LowCh_p592_2_1,
      lg00LowCh_p592_2_2, lg00LowCh_p592_2_3, lg00LowCh_p592_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_592 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 592 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 592)
    (a := 3087) (b := 3604) (len := 3619)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 85 [lg00LowCh_p592_2_0,
      lg00LowCh_p592_2_1, lg00LowCh_p592_2_2, lg00LowCh_p592_2_3, lg00LowCh_p592_2_4]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p592_0 lg00LowCv_p592_1 lg00LowCv_p592_2 lg00LowCv_p592_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p592_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p592_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p592_2_0 (AllP.cons
      lg00LowPg_p592_2_1 (AllP.cons lg00LowPg_p592_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p592_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p592_0 lg00LowPrt_p592_1 lg00LowPrt_p592_2 lg00LowPrt_p592_3)
    lg00LowSv_592

end KAM.LG00Cert

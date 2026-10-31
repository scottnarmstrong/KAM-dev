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
public import KAM.LG00Cert.Full.T629
public import KAM.LG00Cert.Full.T630
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 631 (generated)

Pieces: Cp388_2_6 (chunk), Cp388_2_7 (chunk), Hp388_2 (head), Rp388_2 (part), Cvp388_3 (decide),
  Gp388_3_0 (group), Rp388_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p388_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 3619] 2 105 9000 lg00FullCh_p388_2_6 = true := by
  decide +kernel

theorem lg00FullCk_p388_2_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 3619] 2 105 10500 lg00FullCh_p388_2_7 = true := by
  decide +kernel

theorem lg00FullHd_p388_2 :
    partHeadOk lg00Cert.cfgFull [0, 3619]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3604).1.poly)
      2 128 105 0 (chunksLen [lg00FullCh_p388_2_0, lg00FullCh_p388_2_1, lg00FullCh_p388_2_2,
        lg00FullCh_p388_2_3, lg00FullCh_p388_2_4, lg00FullCh_p388_2_5, lg00FullCh_p388_2_6,
        lg00FullCh_p388_2_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p388_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 3619]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3604).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 105 [lg00FullCh_p388_2_0, lg00FullCh_p388_2_1,
        lg00FullCh_p388_2_2, lg00FullCh_p388_2_3, lg00FullCh_p388_2_4, lg00FullCh_p388_2_5,
        lg00FullCh_p388_2_6, lg00FullCh_p388_2_7]) :=
  realPart_of_chunks lg00FullHd_p388_2 (ChunksOk.cons lg00FullCk_p388_2_0 (ChunksOk.cons
    lg00FullCk_p388_2_1 (ChunksOk.cons lg00FullCk_p388_2_2 (ChunksOk.cons lg00FullCk_p388_2_3
    (ChunksOk.cons lg00FullCk_p388_2_4 (ChunksOk.cons lg00FullCk_p388_2_5 (ChunksOk.cons
    lg00FullCk_p388_2_6 (ChunksOk.cons lg00FullCk_p388_2_7 ChunksOk.nil))))))))

theorem lg00FullCv_p388_3 :
    coverOk lg00Cert.cfgFull [0, 3619] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p388_3_0 :
    groupOk lg00Cert.cfgFull [0, 3619]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3604).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p388_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 3619]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3604).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

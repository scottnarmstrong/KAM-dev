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
public import KAM.LG00Cert.Full.D18
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 702 (generated)

Pieces: Cx441_1_3_3 (chunk), Cx441_1_3_4 (chunk), Cx441_1_3_5 (chunk), Cx441_1_3_6 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_x441_1_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) lg00Cert.weight [1, 1]
      3 105 4500 lg00FullCh_x441_1_3_3 = true := by
  decide +kernel

theorem lg00FullCk_x441_1_3_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) lg00Cert.weight [1, 1]
      3 105 6000 lg00FullCh_x441_1_3_4 = true := by
  decide +kernel

theorem lg00FullCk_x441_1_3_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) lg00Cert.weight [1, 1]
      3 105 7500 lg00FullCh_x441_1_3_5 = true := by
  decide +kernel

theorem lg00FullCk_x441_1_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) lg00Cert.weight [1, 1]
      3 105 9000 lg00FullCh_x441_1_3_6 = true := by
  decide +kernel

end KAM.LG00Cert

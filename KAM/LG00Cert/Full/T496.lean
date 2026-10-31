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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 496 (generated)

Pieces: Gi315_2_0 (group), Ri315_2 (part), Cvi315_3 (decide), Gi315_3_0 (group), Ri315_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_i315_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_i315_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_i315_3 :
    coverOk (lg00Cert.cfgFull.forWitness 2 0) [2] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_i315_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_i315_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert

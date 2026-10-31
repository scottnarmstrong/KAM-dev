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
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1904 (generated)

Pieces: PlanHd (plan), PlanS0 (plan), PlanS1 (plan), PlanS2 (plan), PlanS3 (plan), PlanS4 (plan),
  PlanS5 (plan), PlanS6 (plan), PlanS7 (plan), PlanS8 (plan), PlanS9 (plan).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanLowHd :
    planHeadOk lg00CkptLow lg00Jet.prog.ops.length = true := by
  decide +kernel

theorem lg00PlanLowS_0 :
    ((lg00CkptLow.segs.drop 0).take 68).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_1 :
    ((lg00CkptLow.segs.drop 68).take 68).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_2 :
    ((lg00CkptLow.segs.drop 136).take 64).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_3 :
    ((lg00CkptLow.segs.drop 200).take 61).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_4 :
    ((lg00CkptLow.segs.drop 261).take 68).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_5 :
    ((lg00CkptLow.segs.drop 329).take 57).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_6 :
    ((lg00CkptLow.segs.drop 386).take 61).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_7 :
    ((lg00CkptLow.segs.drop 447).take 73).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_8 :
    ((lg00CkptLow.segs.drop 520).take 64).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_9 :
    ((lg00CkptLow.segs.drop 584).take 64).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

end KAM.LG00Cert

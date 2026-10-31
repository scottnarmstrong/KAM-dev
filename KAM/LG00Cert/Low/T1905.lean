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
# LG00 Low stage, module 1905 (generated)

Pieces: PlanS10 (plan), PlanS11 (plan), PlanS12 (plan), PlanS13 (plan), PlanS14 (plan), PlanS15
  (plan), PlanS16 (plan), PlanS17 (plan), PlanS18 (plan), PlanL0 (plan), PlanL1 (plan).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanLowS_10 :
    ((lg00CkptLow.segs.drop 648).take 57).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_11 :
    ((lg00CkptLow.segs.drop 705).take 64).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_12 :
    ((lg00CkptLow.segs.drop 769).take 65).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_13 :
    ((lg00CkptLow.segs.drop 834).take 56).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_14 :
    ((lg00CkptLow.segs.drop 890).take 60).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_15 :
    ((lg00CkptLow.segs.drop 950).take 66).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_16 :
    ((lg00CkptLow.segs.drop 1016).take 60).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_17 :
    ((lg00CkptLow.segs.drop 1076).take 80).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowS_18 :
    ((lg00CkptLow.segs.drop 1156).take 7).all (segImpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_0 :
    ((lg00CkptLow.ledger.drop 0).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_1 :
    ((lg00CkptLow.ledger.drop 214).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

end KAM.LG00Cert

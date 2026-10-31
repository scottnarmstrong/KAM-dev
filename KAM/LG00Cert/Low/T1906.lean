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
# LG00 Low stage, module 1906 (generated)

Pieces: PlanL2 (plan), PlanL3 (plan), PlanL4 (plan), PlanL5 (plan), PlanL6 (plan), PlanL7 (plan),
  PlanL8 (plan), PlanL9 (plan), PlanL10 (plan), PlanL11 (plan), PlanL12 (plan).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanLowL_2 :
    ((lg00CkptLow.ledger.drop 428).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_3 :
    ((lg00CkptLow.ledger.drop 642).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_4 :
    ((lg00CkptLow.ledger.drop 856).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_5 :
    ((lg00CkptLow.ledger.drop 1070).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_6 :
    ((lg00CkptLow.ledger.drop 1284).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_7 :
    ((lg00CkptLow.ledger.drop 1498).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_8 :
    ((lg00CkptLow.ledger.drop 1712).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_9 :
    ((lg00CkptLow.ledger.drop 1926).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_10 :
    ((lg00CkptLow.ledger.drop 2140).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_11 :
    ((lg00CkptLow.ledger.drop 2354).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_12 :
    ((lg00CkptLow.ledger.drop 2568).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

end KAM.LG00Cert

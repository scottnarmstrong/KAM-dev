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
public import KAM.Certificate.Torsion.Models
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Full.T1081
public import KAM.LG00Cert.Full.T1089
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1090 (generated)

Pieces: PlanS1 (plan), PlanS2 (plan), PlanS3 (plan), PlanS4 (plan), PlanL0 (plan), PlanL1 (plan),
  PlanL2 (plan), PlanL3 (plan), PlanL4 (plan), Plan (plan), Want (plan).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanFullS_1 :
    ((lg00CkptFull.segs.drop 139).take 136).all (segImpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullS_2 :
    ((lg00CkptFull.segs.drop 275).take 144).all (segImpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullS_3 :
    ((lg00CkptFull.segs.drop 419).take 128).all (segImpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullS_4 :
    ((lg00CkptFull.segs.drop 547).take 124).all (segImpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullL_0 :
    ((lg00CkptFull.ledger.drop 0).take 372).all (ledExpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullL_1 :
    ((lg00CkptFull.ledger.drop 372).take 372).all (ledExpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullL_2 :
    ((lg00CkptFull.ledger.drop 744).take 372).all (ledExpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullL_3 :
    ((lg00CkptFull.ledger.drop 1116).take 372).all (ledExpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFullL_4 :
    ((lg00CkptFull.ledger.drop 1488).take 35).all (ledExpOk lg00CkptFull) = true := by
  decide +kernel

theorem lg00PlanFull : lg00CkptFull.planOk lg00Jet.prog.ops.length = true :=
  planOk_of_parts (ss := [139, 136, 144, 128, 124]) (ls := [372, 372, 372, 372, 35]) lg00PlanFullHd
    (ChunkAll.cons lg00PlanFullS_0 (ChunkAll.cons lg00PlanFullS_1 (ChunkAll.cons lg00PlanFullS_2
    (ChunkAll.cons lg00PlanFullS_3 (ChunkAll.cons lg00PlanFullS_4 ChunkAll.nil)))))
    (by decide +kernel) (ChunkAll.cons lg00PlanFullL_0 (ChunkAll.cons lg00PlanFullL_1
    (ChunkAll.cons lg00PlanFullL_2 (ChunkAll.cons lg00PlanFullL_3 (ChunkAll.cons lg00PlanFullL_4
    ChunkAll.nil))))) (by decide +kernel)

theorem lg00WantFull : lg00CkptFull.wantedOk (d1Slots 2 lg00Jet) = true := by
  decide +kernel

theorem lg00WantEFull : lg00CkptFull.wantedOk [lg00Jet.v0] = true := by
  decide +kernel

end KAM.LG00Cert

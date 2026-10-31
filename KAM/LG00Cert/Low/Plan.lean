/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.Ckpt
public import KAM.Certificate.Torsion.Models

/-!
# LG00 cfgLow: plan and wanted checks (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanLow : lg00CkptLow.planOk lg00Jet.prog.ops.length = true := by
  decide +kernel

theorem lg00WantLow : lg00CkptLow.wantedOk (torsionSlots 2 lg00Jet) = true := by
  decide +kernel

end KAM.LG00Cert

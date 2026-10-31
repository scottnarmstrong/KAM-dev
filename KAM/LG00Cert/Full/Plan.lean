/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt

/-!
# LG00 cfgFull: plan and wanted checks (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanFull : lg00CkptFull.planOk lg00Jet.prog.ops.length = true := by
  decide +kernel

theorem lg00WantFull : lg00CkptFull.wantedOk (d1Slots 2 lg00Jet) = true := by
  decide +kernel

theorem lg00WantEFull : lg00CkptFull.wantedOk [lg00Jet.v0] = true := by
  decide +kernel

end KAM.LG00Cert

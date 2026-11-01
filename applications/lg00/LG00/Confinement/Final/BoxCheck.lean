/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Box.Balls.All
public import LG00.JetBridge
public import LG00.TP.Data.Cert

/-!
# LG00-CONF final assembly: CF2, CF3 on the box (the disc pass of `T′`'s certificate)

`conf_boxDeriv : checkBoxDeriv LG00.TP.lg00Cert lg00ConfBox = true`. This is the statement of
LG00-T2's `LG00.conf_box` (`LG00/ConfCommon.lean`). The proof differs: it rewrites the
certificate's jet to the jet bridge's literal (`lg00Ham_jet`) before both kernel decisions. The
generated proof decides the slot bounds on `c.ham.jet` itself, so the kernel recompiles the
Hamiltonian's jet, and that build exceeds 4 GB. The disc pass is LG00-T2's
(`LG00.Box.lg00BoxSlpBalls`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate LG00

/-- **CF2, CF3**: the box lies in the polydisc, and the disc pass of the jet on it gives the slot
bounds `∂H/∂a₂ ≤ -m` and `|∂H/∂a₁| ≤ M`. -/
theorem conf_boxDeriv : checkBoxDeriv LG00.TP.lg00Cert lg00ConfBox = true := by
  have hb : LG00.TP.lg00Cert.ham.jet.prog.balls 2 lg00ConfBox.weight lg00ConfBox.centre
      lg00ConfBox.radius LG00.TP.lg00Cert.expOrder = some Box.lg00BallAcc40.reverse := by
    show lg00Ham.jet.prog.balls 2 lg00ConfBox.weight lg00ConfBox.centre lg00ConfBox.radius 30 = _
    rw [lg00Ham_jet]
    exact Box.lg00BoxSlpBalls
  have hok : boxSlotsOk LG00.TP.lg00Cert.ham.jet Box.lg00BallAcc40.reverse lg00ConfBox.m
      lg00ConfBox.M = true := by
    show boxSlotsOk lg00Ham.jet _ _ _ = true
    rw [lg00Ham_jet]
    decide +kernel
  exact checkBoxDeriv_of_balls hb (by decide +kernel) hok

end LG00.Confinement

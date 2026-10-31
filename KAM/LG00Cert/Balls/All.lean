/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Balls.T0
public import KAM.LG00Cert.Balls.T1
public import KAM.LG00Cert.Balls.T2
public import KAM.LG00Cert.Balls.T3
public import KAM.LG00Cert.Balls.T4
public import KAM.LG00Cert.Balls.T5
public import KAM.LG00Cert.Balls.T6
public import KAM.LG00Cert.Balls.T7
public import KAM.LG00Cert.Balls.T8
public import KAM.LG00Cert.Balls.T9
public import KAM.LG00Cert.Balls.T10
public import KAM.LG00Cert.Balls.T11
public import KAM.LG00Cert.Balls.T12
public import KAM.LG00Cert.Balls.T13
public import KAM.LG00Cert.Balls.T14
public import KAM.LG00Cert.Balls.T15
public import KAM.LG00Cert.Balls.T16
public import KAM.LG00Cert.Balls.T17
public import KAM.LG00Cert.Balls.T18
public import KAM.LG00Cert.Balls.T19
public import KAM.LG00Cert.Balls.T20
public import KAM.LG00Cert.Balls.T21
public import KAM.LG00Cert.Balls.T22
public import KAM.LG00Cert.Balls.T23
public import KAM.LG00Cert.Balls.T24
public import KAM.LG00Cert.Balls.T25
public import KAM.LG00Cert.Balls.T26
public import KAM.LG00Cert.Balls.T27
public import KAM.LG00Cert.Balls.T28
public import KAM.LG00Cert.Balls.T29
public import KAM.LG00Cert.Balls.T30
public import KAM.LG00Cert.Balls.T31
public import KAM.LG00Cert.Balls.T32
public import KAM.LG00Cert.Balls.T33
public import KAM.LG00Cert.Balls.T34
public import KAM.LG00Cert.Balls.T35
public import KAM.LG00Cert.Balls.T36
public import KAM.LG00Cert.Balls.T37
public import KAM.LG00Cert.Balls.T38
public import KAM.LG00Cert.Balls.T39
public import KAM.LG00Cert.Pilot.JetBridge
public import KAM.LG00Cert.Kernel.Bridges

/-!
# The LG00 disc pass (generated)

The chained chunk theorems and the landed pass of the literal jet.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- The landed disc pass of the literal jet on the domain, chunk by chunk. -/
theorem lg00BallsAll : lg00BR 0 lg00BallAcc0 lg00Jet.prog.ops = some lg00BallAcc40 := by
  show lg00BR 0 lg00BallAcc0
      (lg00Ops0 ++ (lg00Ops1 ++ (lg00Ops2 ++ (lg00Ops3 ++ (lg00Ops4 ++ (lg00Ops5 ++ (lg00Ops6 ++
        (lg00Ops7 ++ (lg00Ops8 ++ (lg00Ops9 ++ (lg00Ops10 ++ (lg00Ops11 ++ (lg00Ops12 ++ (lg00Ops13
        ++ (lg00Ops14 ++ (lg00Ops15 ++ (lg00Ops16 ++ (lg00Ops17 ++ (lg00Ops18 ++ (lg00Ops19 ++
        (lg00Ops20 ++ (lg00Ops21 ++ (lg00Ops22 ++ (lg00Ops23 ++ (lg00Ops24 ++ (lg00Ops25 ++
        (lg00Ops26 ++ (lg00Ops27 ++ (lg00Ops28 ++ (lg00Ops29 ++ (lg00Ops30 ++ (lg00Ops31 ++
        (lg00Ops32 ++ (lg00Ops33 ++ (lg00Ops34 ++ (lg00Ops35 ++ (lg00Ops36 ++ (lg00Ops37 ++
        (lg00Ops38 ++ (lg00Ops39)))))))))))))))))))))))))))))))))))))))) = _
  unfold lg00BR
  rw [ballsRev_step (k' := 200) lg00Balls0 (by decide +kernel)]
  rw [ballsRev_step (k' := 400) lg00Balls1 (by decide +kernel)]
  rw [ballsRev_step (k' := 600) lg00Balls2 (by decide +kernel)]
  rw [ballsRev_step (k' := 800) lg00Balls3 (by decide +kernel)]
  rw [ballsRev_step (k' := 1000) lg00Balls4 (by decide +kernel)]
  rw [ballsRev_step (k' := 1200) lg00Balls5 (by decide +kernel)]
  rw [ballsRev_step (k' := 1400) lg00Balls6 (by decide +kernel)]
  rw [ballsRev_step (k' := 1600) lg00Balls7 (by decide +kernel)]
  rw [ballsRev_step (k' := 1800) lg00Balls8 (by decide +kernel)]
  rw [ballsRev_step (k' := 2000) lg00Balls9 (by decide +kernel)]
  rw [ballsRev_step (k' := 2200) lg00Balls10 (by decide +kernel)]
  rw [ballsRev_step (k' := 2400) lg00Balls11 (by decide +kernel)]
  rw [ballsRev_step (k' := 2600) lg00Balls12 (by decide +kernel)]
  rw [ballsRev_step (k' := 2800) lg00Balls13 (by decide +kernel)]
  rw [ballsRev_step (k' := 3000) lg00Balls14 (by decide +kernel)]
  rw [ballsRev_step (k' := 3200) lg00Balls15 (by decide +kernel)]
  rw [ballsRev_step (k' := 3400) lg00Balls16 (by decide +kernel)]
  rw [ballsRev_step (k' := 3600) lg00Balls17 (by decide +kernel)]
  rw [ballsRev_step (k' := 3800) lg00Balls18 (by decide +kernel)]
  rw [ballsRev_step (k' := 4000) lg00Balls19 (by decide +kernel)]
  rw [ballsRev_step (k' := 4200) lg00Balls20 (by decide +kernel)]
  rw [ballsRev_step (k' := 4400) lg00Balls21 (by decide +kernel)]
  rw [ballsRev_step (k' := 4600) lg00Balls22 (by decide +kernel)]
  rw [ballsRev_step (k' := 4800) lg00Balls23 (by decide +kernel)]
  rw [ballsRev_step (k' := 5000) lg00Balls24 (by decide +kernel)]
  rw [ballsRev_step (k' := 5200) lg00Balls25 (by decide +kernel)]
  rw [ballsRev_step (k' := 5400) lg00Balls26 (by decide +kernel)]
  rw [ballsRev_step (k' := 5600) lg00Balls27 (by decide +kernel)]
  rw [ballsRev_step (k' := 5800) lg00Balls28 (by decide +kernel)]
  rw [ballsRev_step (k' := 6000) lg00Balls29 (by decide +kernel)]
  rw [ballsRev_step (k' := 6200) lg00Balls30 (by decide +kernel)]
  rw [ballsRev_step (k' := 6400) lg00Balls31 (by decide +kernel)]
  rw [ballsRev_step (k' := 6600) lg00Balls32 (by decide +kernel)]
  rw [ballsRev_step (k' := 6800) lg00Balls33 (by decide +kernel)]
  rw [ballsRev_step (k' := 7000) lg00Balls34 (by decide +kernel)]
  rw [ballsRev_step (k' := 7200) lg00Balls35 (by decide +kernel)]
  rw [ballsRev_step (k' := 7400) lg00Balls36 (by decide +kernel)]
  rw [ballsRev_step (k' := 7600) lg00Balls37 (by decide +kernel)]
  rw [ballsRev_step (k' := 7800) lg00Balls38 (by decide +kernel)]
  exact lg00Balls39

theorem lg00SlpBalls :
    lg00Jet.prog.balls 2 lg00Cert.weightH lg00Cert.centre lg00Cert.radius lg00Cert.expOrder =
      some lg00BallAcc40.reverse :=
  slpBalls_eq_of_rev lg00BallsAll

end KAM.LG00Cert

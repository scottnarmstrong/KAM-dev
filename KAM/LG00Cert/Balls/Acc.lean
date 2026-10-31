/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Balls.N0
public import KAM.LG00Cert.Balls.N1
public import KAM.LG00Cert.Balls.N2
public import KAM.LG00Cert.Balls.N3
public import KAM.LG00Cert.Balls.N4
public import KAM.LG00Cert.Balls.N5
public import KAM.LG00Cert.Balls.N6
public import KAM.LG00Cert.Balls.N7
public import KAM.LG00Cert.Balls.N8
public import KAM.LG00Cert.Balls.N9
public import KAM.LG00Cert.Balls.N10
public import KAM.LG00Cert.Balls.N11
public import KAM.LG00Cert.Balls.N12
public import KAM.LG00Cert.Balls.N13
public import KAM.LG00Cert.Balls.N14
public import KAM.LG00Cert.Balls.N15
public import KAM.LG00Cert.Balls.N16
public import KAM.LG00Cert.Balls.N17
public import KAM.LG00Cert.Balls.N18
public import KAM.LG00Cert.Balls.N19
public import KAM.LG00Cert.Balls.N20
public import KAM.LG00Cert.Balls.N21
public import KAM.LG00Cert.Data.Cert

/-!
# LG00 disc-pass accumulators (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- The landed disc pass on the certificate's domain (the chunk theorems' function). -/
abbrev lg00BR : ℕ → List (CC ℚ × ℚ) → List SlpOp → Option (List (CC ℚ × ℚ)) :=
  ballsRev slpBallPrec 2 lg00Cert.weightH lg00Cert.centre lg00Cert.radius lg00Cert.expOrder

/-- The empty accumulator; `lg00BallAcc<i+1>` adds the new balls of chunk `i`. -/
noncomputable def lg00BallAcc0 : List (CC ℚ × ℚ) := []

noncomputable def lg00BallNew0 : List (CC ℚ × ℚ) :=
  lg00BN0_0 ++ lg00BN0_1
noncomputable def lg00BallAcc1 : List (CC ℚ × ℚ) :=
  lg00BallNew0 ++ lg00BallAcc0

noncomputable def lg00BallNew1 : List (CC ℚ × ℚ) :=
  lg00BN1_0 ++ lg00BN1_1
noncomputable def lg00BallAcc2 : List (CC ℚ × ℚ) :=
  lg00BallNew1 ++ lg00BallAcc1

noncomputable def lg00BallNew2 : List (CC ℚ × ℚ) :=
  lg00BN2_0 ++ lg00BN2_1
noncomputable def lg00BallAcc3 : List (CC ℚ × ℚ) :=
  lg00BallNew2 ++ lg00BallAcc2

noncomputable def lg00BallNew3 : List (CC ℚ × ℚ) :=
  lg00BN3_0 ++ lg00BN3_1
noncomputable def lg00BallAcc4 : List (CC ℚ × ℚ) :=
  lg00BallNew3 ++ lg00BallAcc3

noncomputable def lg00BallNew4 : List (CC ℚ × ℚ) :=
  lg00BN4_0 ++ lg00BN4_1
noncomputable def lg00BallAcc5 : List (CC ℚ × ℚ) :=
  lg00BallNew4 ++ lg00BallAcc4

noncomputable def lg00BallNew5 : List (CC ℚ × ℚ) :=
  lg00BN5_0 ++ lg00BN5_1
noncomputable def lg00BallAcc6 : List (CC ℚ × ℚ) :=
  lg00BallNew5 ++ lg00BallAcc5

noncomputable def lg00BallNew6 : List (CC ℚ × ℚ) :=
  lg00BN6_0 ++ lg00BN6_1
noncomputable def lg00BallAcc7 : List (CC ℚ × ℚ) :=
  lg00BallNew6 ++ lg00BallAcc6

noncomputable def lg00BallNew7 : List (CC ℚ × ℚ) :=
  lg00BN7_0 ++ lg00BN7_1
noncomputable def lg00BallAcc8 : List (CC ℚ × ℚ) :=
  lg00BallNew7 ++ lg00BallAcc7

noncomputable def lg00BallNew8 : List (CC ℚ × ℚ) :=
  lg00BN8_0 ++ lg00BN8_1
noncomputable def lg00BallAcc9 : List (CC ℚ × ℚ) :=
  lg00BallNew8 ++ lg00BallAcc8

noncomputable def lg00BallNew9 : List (CC ℚ × ℚ) :=
  lg00BN9_0 ++ lg00BN9_1
noncomputable def lg00BallAcc10 : List (CC ℚ × ℚ) :=
  lg00BallNew9 ++ lg00BallAcc9

noncomputable def lg00BallNew10 : List (CC ℚ × ℚ) :=
  lg00BN10_0 ++ lg00BN10_1
noncomputable def lg00BallAcc11 : List (CC ℚ × ℚ) :=
  lg00BallNew10 ++ lg00BallAcc10

noncomputable def lg00BallNew11 : List (CC ℚ × ℚ) :=
  lg00BN11_0 ++ lg00BN11_1
noncomputable def lg00BallAcc12 : List (CC ℚ × ℚ) :=
  lg00BallNew11 ++ lg00BallAcc11

noncomputable def lg00BallNew12 : List (CC ℚ × ℚ) :=
  lg00BN12_0 ++ lg00BN12_1
noncomputable def lg00BallAcc13 : List (CC ℚ × ℚ) :=
  lg00BallNew12 ++ lg00BallAcc12

noncomputable def lg00BallNew13 : List (CC ℚ × ℚ) :=
  lg00BN13_0 ++ lg00BN13_1
noncomputable def lg00BallAcc14 : List (CC ℚ × ℚ) :=
  lg00BallNew13 ++ lg00BallAcc13

noncomputable def lg00BallNew14 : List (CC ℚ × ℚ) :=
  lg00BN14_0 ++ lg00BN14_1
noncomputable def lg00BallAcc15 : List (CC ℚ × ℚ) :=
  lg00BallNew14 ++ lg00BallAcc14

noncomputable def lg00BallNew15 : List (CC ℚ × ℚ) :=
  lg00BN15_0 ++ lg00BN15_1
noncomputable def lg00BallAcc16 : List (CC ℚ × ℚ) :=
  lg00BallNew15 ++ lg00BallAcc15

noncomputable def lg00BallNew16 : List (CC ℚ × ℚ) :=
  lg00BN16_0 ++ lg00BN16_1
noncomputable def lg00BallAcc17 : List (CC ℚ × ℚ) :=
  lg00BallNew16 ++ lg00BallAcc16

noncomputable def lg00BallNew17 : List (CC ℚ × ℚ) :=
  lg00BN17_0 ++ lg00BN17_1
noncomputable def lg00BallAcc18 : List (CC ℚ × ℚ) :=
  lg00BallNew17 ++ lg00BallAcc17

noncomputable def lg00BallNew18 : List (CC ℚ × ℚ) :=
  lg00BN18_0 ++ lg00BN18_1
noncomputable def lg00BallAcc19 : List (CC ℚ × ℚ) :=
  lg00BallNew18 ++ lg00BallAcc18

noncomputable def lg00BallNew19 : List (CC ℚ × ℚ) :=
  lg00BN19_0 ++ lg00BN19_1
noncomputable def lg00BallAcc20 : List (CC ℚ × ℚ) :=
  lg00BallNew19 ++ lg00BallAcc19

noncomputable def lg00BallNew20 : List (CC ℚ × ℚ) :=
  lg00BN20_0 ++ lg00BN20_1
noncomputable def lg00BallAcc21 : List (CC ℚ × ℚ) :=
  lg00BallNew20 ++ lg00BallAcc20

noncomputable def lg00BallNew21 : List (CC ℚ × ℚ) :=
  lg00BN21_0 ++ lg00BN21_1
noncomputable def lg00BallAcc22 : List (CC ℚ × ℚ) :=
  lg00BallNew21 ++ lg00BallAcc21

noncomputable def lg00BallNew22 : List (CC ℚ × ℚ) :=
  lg00BN22_0 ++ lg00BN22_1
noncomputable def lg00BallAcc23 : List (CC ℚ × ℚ) :=
  lg00BallNew22 ++ lg00BallAcc22

noncomputable def lg00BallNew23 : List (CC ℚ × ℚ) :=
  lg00BN23_0 ++ lg00BN23_1
noncomputable def lg00BallAcc24 : List (CC ℚ × ℚ) :=
  lg00BallNew23 ++ lg00BallAcc23

noncomputable def lg00BallNew24 : List (CC ℚ × ℚ) :=
  lg00BN24_0 ++ lg00BN24_1
noncomputable def lg00BallAcc25 : List (CC ℚ × ℚ) :=
  lg00BallNew24 ++ lg00BallAcc24

noncomputable def lg00BallNew25 : List (CC ℚ × ℚ) :=
  lg00BN25_0 ++ lg00BN25_1
noncomputable def lg00BallAcc26 : List (CC ℚ × ℚ) :=
  lg00BallNew25 ++ lg00BallAcc25

noncomputable def lg00BallNew26 : List (CC ℚ × ℚ) :=
  lg00BN26_0 ++ lg00BN26_1
noncomputable def lg00BallAcc27 : List (CC ℚ × ℚ) :=
  lg00BallNew26 ++ lg00BallAcc26

noncomputable def lg00BallNew27 : List (CC ℚ × ℚ) :=
  lg00BN27_0 ++ lg00BN27_1
noncomputable def lg00BallAcc28 : List (CC ℚ × ℚ) :=
  lg00BallNew27 ++ lg00BallAcc27

noncomputable def lg00BallNew28 : List (CC ℚ × ℚ) :=
  lg00BN28_0 ++ lg00BN28_1
noncomputable def lg00BallAcc29 : List (CC ℚ × ℚ) :=
  lg00BallNew28 ++ lg00BallAcc28

noncomputable def lg00BallNew29 : List (CC ℚ × ℚ) :=
  lg00BN29_0 ++ lg00BN29_1
noncomputable def lg00BallAcc30 : List (CC ℚ × ℚ) :=
  lg00BallNew29 ++ lg00BallAcc29

noncomputable def lg00BallNew30 : List (CC ℚ × ℚ) :=
  lg00BN30_0 ++ lg00BN30_1
noncomputable def lg00BallAcc31 : List (CC ℚ × ℚ) :=
  lg00BallNew30 ++ lg00BallAcc30

noncomputable def lg00BallNew31 : List (CC ℚ × ℚ) :=
  lg00BN31_0 ++ lg00BN31_1
noncomputable def lg00BallAcc32 : List (CC ℚ × ℚ) :=
  lg00BallNew31 ++ lg00BallAcc31

noncomputable def lg00BallNew32 : List (CC ℚ × ℚ) :=
  lg00BN32_0 ++ lg00BN32_1
noncomputable def lg00BallAcc33 : List (CC ℚ × ℚ) :=
  lg00BallNew32 ++ lg00BallAcc32

noncomputable def lg00BallNew33 : List (CC ℚ × ℚ) :=
  lg00BN33_0 ++ lg00BN33_1
noncomputable def lg00BallAcc34 : List (CC ℚ × ℚ) :=
  lg00BallNew33 ++ lg00BallAcc33

noncomputable def lg00BallNew34 : List (CC ℚ × ℚ) :=
  lg00BN34_0 ++ lg00BN34_1
noncomputable def lg00BallAcc35 : List (CC ℚ × ℚ) :=
  lg00BallNew34 ++ lg00BallAcc34

noncomputable def lg00BallNew35 : List (CC ℚ × ℚ) :=
  lg00BN35_0 ++ lg00BN35_1
noncomputable def lg00BallAcc36 : List (CC ℚ × ℚ) :=
  lg00BallNew35 ++ lg00BallAcc35

noncomputable def lg00BallNew36 : List (CC ℚ × ℚ) :=
  lg00BN36_0 ++ lg00BN36_1
noncomputable def lg00BallAcc37 : List (CC ℚ × ℚ) :=
  lg00BallNew36 ++ lg00BallAcc36

noncomputable def lg00BallNew37 : List (CC ℚ × ℚ) :=
  lg00BN37_0 ++ lg00BN37_1
noncomputable def lg00BallAcc38 : List (CC ℚ × ℚ) :=
  lg00BallNew37 ++ lg00BallAcc37

noncomputable def lg00BallNew38 : List (CC ℚ × ℚ) :=
  lg00BN38_0 ++ lg00BN38_1
noncomputable def lg00BallAcc39 : List (CC ℚ × ℚ) :=
  lg00BallNew38 ++ lg00BallAcc38

noncomputable def lg00BallNew39 : List (CC ℚ × ℚ) :=
  lg00BN39_0
noncomputable def lg00BallAcc40 : List (CC ℚ × ℚ) :=
  lg00BallNew39 ++ lg00BallAcc39

end KAM.LG00Cert

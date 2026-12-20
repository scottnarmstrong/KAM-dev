/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Arithmetic.PlanarSummaryForwardB
public import SJSUFull.Arithmetic.PlanarSummaryBackwardB

/-! Reduction of the two sequences of 400 records and comparison for one million years. -/

public section
namespace PlanarSummary

-- Keep the instances in the module that reduces the two equalities.
deriving instance DecidableEq for Range, Observations, Summary

@[expose] def forwardRows : List Row :=
  [forwardPart0, forwardPart1, forwardPart2, forwardPart3, forwardPart4, forwardPart5, forwardPart6,
    forwardPart7, forwardPart8, forwardPart9, forwardPart10, forwardPart11, forwardPart12,
    forwardPart13, forwardPart14, forwardPart15].flatten

@[expose] def backwardRows : List Row :=
  [backwardPart0, backwardPart1, backwardPart2, backwardPart3, backwardPart4, backwardPart5,
    backwardPart6, backwardPart7, backwardPart8, backwardPart9, backwardPart10, backwardPart11,
    backwardPart12, backwardPart13, backwardPart14, backwardPart15].flatten

@[expose] def forwardSummary : Summary :=
  ⟨4000000, true, 3872987543196986139187247726038734470630285129836, 36985360283947061,
    ⟨⟨54080955749999, 54117981065871⟩, ⟨190118925306, 1077380298123⟩,
     ⟨29344265790630, 29589816626568⟩, ⟨15608562546, 2270009855099⟩,
     ⟨14565867667221, 14734088443725⟩, ⟨2171193658, 1261079541303⟩⟩⟩

@[expose] def backwardSummary : Summary :=
  ⟨4000000, true, 4547244637646876133123718164627718884617123750942, 35171643474369154,
    ⟨⟨54080984827579, 54117924020544⟩, ⟨190644333993, 1075855398094⟩,
     ⟨29344326682965, 29589443227636⟩, ⟨15369129490, 2273267497520⟩,
     ⟨14565877270301, 14734143225393⟩, ⟨1692984844, 1255102959196⟩⟩⟩

/-- Reduce every recorded block, separately in each time direction. -/
theorem forwardReduction : forwardRows.foldl appendRow empty = forwardSummary := by
  decide +kernel

theorem backwardReduction : backwardRows.foldl appendRow empty = backwardSummary := by
  decide +kernel

@[expose] def Q : Rat := 1
@[expose] def K : Rat := 12
@[expose] def D : Rat := 2*Q / 10^16
@[expose] def E : Rat := 2/10^32
@[expose] def u : Rat := 1/2^160
@[expose] def σ : Rat := 1/2^96
@[expose] def ρ : Rat := (1/1000000000000000000000)
@[expose] def startRadius (s : Summary) : Rat :=
  (1001/1000) * (s.peakStart : Rat) / 2^32 * (ρ+u)

/-- Upper bound on the sum of the increments at the fixed initial radius.
Only the coefficient of R squared needs a block-dependent estimate. -/
@[expose] def summedIncrement (s : Summary) : Rat :=
  let R := startRadius s
  let Z := 10000 * (1001/1000) * (s.weighted : Rat) / 2^128
  4000000*12000000 *
      (4/15 * (E + D*R + Q*(16*R*(E/30) + (E/30)^2)) + 2*u + 2*K*σ*R) +
    4/15 * Q * (4*R/3)^2 * Z

@[expose] def passes (s : Summary) : Prop :=
  let R := startRadius s
  s.endTick = 4000000 ∧ s.valid = true ∧
  1/(1-1/2^12-K*11000000/2^60) ≤ 1001/1000 ∧
  0 < R ∧ summedIncrement s ≤ (9/10)*R ∧
  6*(10*R) < 1/10^12 ∧ 8*(10*R) + E/30 < 1/100

theorem comparison : passes forwardSummary ∧ passes backwardSummary := by
  unfold passes
  decide +kernel

structure Elements where
  lo : Rat
  hi : Rat
  emin : Rat
  emax : Rat

@[expose] def lower (x : Range) : Rat := (x.low : Rat)/2^48 - 1/10^8
@[expose] def upper (x : Range) : Rat := ((x.high : Rat)+1)/2^48 + 1/10^8

/-- Validate outward-rounded vertex intervals and the two enlargements.
The symbols a, e refer to records for 1/a and e squared. -/
@[expose] def planet (a e : Range) (node target : Elements)
    (l b f speed perturbation : Rat) : Prop :=
  let da := 2*b^2*speed*perturbation/39
  let de := 2*b*(1+f)*speed*perturbation/39
  0 < lower a ∧ lower a ≤ upper a ∧
  0 < node.lo ∧ node.lo ≤ 1 / upper a ∧ 1 / lower a ≤ node.hi ∧
  0 ≤ node.emin ∧ (node.emin = 0 ∨ node.emin^2 ≤ lower e) ∧
  0 < node.emax ∧ upper e ≤ node.emax^2 ∧
  0 < speed ∧ 40*(1+f)/(l*(1-f)) ≤ speed^2 ∧
  l < node.lo - da/4 ∧ node.hi + da/4 < b ∧ node.emax + de/4 < f ∧
  0 < target.lo ∧ target.lo ≤ node.lo - da/8 ∧ node.hi + da/8 ≤ target.hi ∧
  0 ≤ target.emin ∧ (target.emin = 0 ∨ target.emin ≤ node.emin - de/8) ∧
  node.emax + de/8 ≤ target.emax ∧ target.emax < 1

@[expose] def cJ : Rat := (200/209471)
@[expose] def cS : Rat := (2/6997)
@[expose] def cU : Rat := (50/1145149)

@[expose] def pJ : Rat := (51/10)*(1-7/100)
@[expose] def pS : Rat := (93/10)*(1-1/10)
@[expose] def pU : Rat := (185/10)*(1-8/100)
@[expose] def bJ : Rat := (53/10)*(1+7/100)
@[expose] def bS : Rat := (98/10)*(1+1/10)
@[expose] def term (c sep peri : Rat) : Rat := 40*c*(1/sep^2 + 1/peri^2)
@[expose] def pertJ : Rat := term cS (pS-bJ) pS + term cU (pU-bJ) pU
@[expose] def pertS : Rat := term cJ (pS-bJ) pJ + term cU (pU-bS) pU
@[expose] def pertU : Rat := term cJ (pU-bJ) pJ + term cS (pU-bS) pS
@[expose] def both : Observations := merge forwardSummary.obs backwardSummary.obs

@[expose] def nodeJ : Elements :=
  ⟨(13002839/2500000), (52046971/10000000), (259889/10000000), (618679/10000000)⟩
@[expose] def nodeS : Elements :=
  ⟨(47562807/5000000), (47960819/5000000), (36943/5000000), (449341/5000000)⟩
@[expose] def nodeU : Elements :=
  ⟨(95517913/5000000), (193242887/10000000), (3063/1250000), (167337/2500000)⟩
@[expose] def targetJ : Elements := ⟨(519/100), (261/50), (1/40), (8/125)⟩
@[expose] def targetS : Elements := ⟨(949/100), (481/50), (1/200), (23/250)⟩
@[expose] def targetU : Elements := ⟨(1907/100), (484/25), (1/1000), (69/1000)⟩

@[expose] def peri (x : Elements) : Rat := x.lo*(1-x.emax)
@[expose] def apo (x : Elements) : Rat := x.hi*(1+x.emax)

theorem jupiter :
    planet both.aj both.ej nodeJ targetJ (51/10) (53/10) (7/100) (31/10) pertJ := by
  unfold planet
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

theorem saturn :
    planet both.asat both.esat nodeS targetS (93/10) (98/10) (1/10) (24/10) pertS := by
  unfold planet
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

theorem uranus :
    planet both.au both.eu nodeU targetU (185/10) 20 (8/100) (17/10) pertU := by
  unfold planet
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

theorem separations :
    0 < pJ ∧ bJ < pS ∧ bS < pU ∧
    (60723/12500) ≤ peri targetJ ∧ (76571/25000) ≤ peri targetS - apo targetJ ∧
    (724913/100000) ≤ peri targetU - apo targetS := by
  decide +kernel

end PlanarSummary

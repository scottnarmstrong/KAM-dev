/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Init

/-!
# Arithmetic of the proposed ten-body computation

All durations are active CPU time in centiseconds. This module checks
what follows from a choice of rates and calendar. It does not read a
clock, bound the duration of a program or prove a statement about motion.
The rates use user plus system, in the order worker, generator, join.
The executable guards and the independent Python check read the nine files.
-/
@[expose] public section
namespace PlanetaryStability.Allocation

/-- Cost of one aligned worker, one checkpoint advance and one join. -/
structure Rates where
  worker : Nat
  advance : Nat
  join : Nat

def pilot : Rates := ⟨82153 + 2024, 10210 + 53, 35 + 18⟩
def repeatRun : Rates := ⟨109302 + 3521, 13349 + 104, 45 + 22⟩
def clean : Rates := ⟨110597 + 4078, 12410 + 76, 39 + 24⟩

/-- Read a GNU time line with exactly two decimal places. -/
private def centiseconds (line label : String) : Option Nat := do
  let [field, value] := line.splitOn ": " | none
  guard (field == "\t" ++ label ++ " time (seconds)")
  let [s, cs] := value.splitOn "." | none
  guard (cs.length == 2)
  let a ← s.toNat?
  let b ← cs.toNat?
  return 100 * a + b

/-- Executed while this file loads. The proofs below take the rates as data. -/
private def recorded (log task : String) : Option Nat := do
  let lines := log.splitOn "\n"
  let header :: user :: system :: rest := lines | none
  guard (header == "\tCommand being timed: \"./run " ++ task ++ "\"")
  guard (rest.reverse.take 2 == ["", "\tExit status: 0"])
  let u ← centiseconds user "User"
  let s ← centiseconds system "System"
  return u + s

-- These executable checks do not occur in the proofs of the six theorems.
#guard recorded (include_str "measurements/worker.time") "work 0 0 0" == some pilot.worker
#guard recorded (include_str "measurements/prepare.time") "prepare 150250" == some pilot.advance
#guard recorded (include_str "measurements/join.time") "work 0 1 0" == some pilot.join
#guard recorded (include_str "rebuild/worker.time") "benchmark worker" == some repeatRun.worker
#guard recorded (include_str "rebuild/prepare.time") "prepare 150250" == some repeatRun.advance
#guard recorded (include_str "rebuild/join.time") "benchmark join" == some repeatRun.join
#guard recorded (include_str "clean/worker.time") "benchmark worker" == some clean.worker
#guard recorded (include_str "clean/prepare.time") "prepare 150250" == some clean.advance
#guard recorded (include_str "clean/join.time") "benchmark join" == some clean.join

def years := 1000000
def stage := 50000
def stride := 250
def span := 25
def stages := years / stage
def workers := stages * (stage / span)

/-- Number of output objects after one level of groups of at most 16. -/
def level (n : Nat) := (n + 15) / 16

/-- Joins start from individual years, even though a single worker proves 25. -/
def layers : List Nat :=
  let a := level stage
  let b := level a
  let c := level b
  [a, b, c, level c]

def joins := stages * layers.sum

/-- For each checkpoint, advance from that checkpoint to each worker's start. -/
def offsets : List Nat := (List.range (stride / span)).map (fun i => i * span)
def replayYears := (years / stride) * offsets.sum

theorem counts :
    stages = 20 ∧ workers = 40000 ∧ workers * span = years ∧
    layers = [3125, 196, 13, 1] ∧ joins = 66700 ∧
    offsets = [0, 25, 50, 75, 100, 125, 150, 175, 200, 225] ∧
    offsets.sum = 1125 ∧ replayYears = 4500000 ∧ replayYears % stride = 0 := by
  decide

/-- Model with uniform rates and a complete starting inventory of saved intervals.
Replay and the serial advances are charged at the same rate. -/
def active (r : Rates) (saves : Nat) : Nat :=
  workers * r.worker + (replayYears / stride) * r.advance +
    joins * r.join + r.advance * (years / stride - saves)

def original := 200000 / stride
def hour := 360000

/-- The four terms of the original projection, separately in centiseconds. -/
theorem accounting (r : Rates) :
    active r original =
      40000 * r.worker + 18000 * r.advance + 66700 * r.join + 3200 * r.advance := by
  exact congrArg (Nat.add _) (Nat.mul_comm r.advance 3200)

theorem reference :
    active pilot original = 3588190700 ∧
    9967196 * hour < 1000 * active pilot original ∧
    1000 * active pilot original < 9967197 * hour ∧
    (1000 * active pilot original + hour / 2) / hour = 9967196 ∧
    (5 * active pilot original + 2 * hour) / (4 * hour) = 12459 := by
  decide

/-- Alternative rates on the same calendar. Neither fits the 10,000-hour cap. -/
theorem repetitions :
    active repeatRun original = 4802592500 ∧
    active clean original = 4855905300 ∧
    10000 * hour < active repeatRun original ∧ 10000 * hour < active clean original := by
  decide

/-- The new inventory saves 200 serial advances and no work on the proof itself. -/
theorem updated (r : Rates) :
    active r (250000 / stride) + r.advance * 200 = active r original := by
  exact (Nat.add_assoc _ (r.advance * 3000) (r.advance * 200)).trans
    (congrArg (Nat.add _) (Nat.mul_add r.advance 3000 200).symm)

private theorem boundary (f : Nat → Nat) (k limit : Nat)
    (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (fits : f k ≤ limit) (over : limit < f (k+1)) (w : Nat) :
    f w ≤ limit ↔ w ≤ k := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun larger =>
      Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le over (mono (k+1) w larger)))
  · intro h
    exact Nat.le_trans (mono w k h) fits

/-- Largest aligned worker price, with the other rates fixed at their pilot values.
The second inequality applies the 25 percent contingency to all four terms. -/
theorem cap (w : Nat) :
    let t := active { pilot with worker := w } original
    (t ≤ 10000 * hour ↔ w ≤ 84472) ∧ (5 * t ≤ 4 * (10000 * hour) ↔ w ≤ 66472) := by
  let f := fun t => active { pilot with worker := t } original
  have mono : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b h
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left workers h) _) _) _
  exact ⟨boundary f 84472 (10000 * hour) mono (by decide) (by decide) w,
    boundary (fun u => 5 * f u) 66472 (4 * (10000 * hour))
      (fun a b h => Nat.mul_le_mul_left 5 (mono a b h)) (by decide) (by decide) w⟩

#print axioms counts
#print axioms accounting
#print axioms reference
#print axioms repetitions
#print axioms updated
#print axioms cap

end PlanetaryStability.Allocation
end

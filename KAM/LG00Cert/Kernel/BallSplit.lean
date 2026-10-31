/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Certificate.Expr.Ball

/-!
# LG00-CERT: the disc pass in chunks

The landed disc pass `Slp.balls` is the tail-recursive `ballsRev` on the reversed accumulator. A
program of thousands of operations is checked in chunks: `ballsRev_append` splits the pass at an
append, and a chunk is certified by the Boolean check `ballChunkOk` (run the chunk from the
literal accumulator `racc` and compare the new balls with a literal `new`, tail-recursively), whose
soundness `ballsRev_of_chunkOk` gives `ballsRev … racc ops = some (new ++ racc)`.
Computation-only: no landed definition changes.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- Tail-recursive equality of ball lists. -/
def ballsBeq : List (CC ℚ × ℚ) → List (CC ℚ × ℚ) → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    decide (a.1.re = b.1.re) && decide (a.1.im = b.1.im) && decide (a.2 = b.2) && ballsBeq as bs
  | _, _ => false

theorem eq_of_ballsBeq : ∀ {l l' : List (CC ℚ × ℚ)}, ballsBeq l l' = true → l = l'
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ballsBeq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨⟨ar, ai⟩, a2⟩ := a
    obtain ⟨⟨br, bi⟩, b2⟩ := b
    simp only at h1 h2 h3
    subst h1 h2 h3
    rw [eq_of_ballsBeq h4]
  | [], _ :: _, h => by simp [ballsBeq] at h
  | _ :: _, [], h => by simp [ballsBeq] at h

variable {P n : ℕ} {WH : CertWeight} {centre radius : List ℚ} {taylorN : ℕ}

theorem ballsRev_append (o₁ o₂ : List SlpOp) : ∀ (k : ℕ) (racc : List (CC ℚ × ℚ)),
    ballsRev P n WH centre radius taylorN k racc (o₁ ++ o₂) =
      (ballsRev P n WH centre radius taylorN k racc o₁).bind
        (fun r => ballsRev P n WH centre radius taylorN (k + o₁.length) r o₂) := by
  induction o₁ with
  | nil => intro k racc; simp [ballsRev]
  | cons op ops ih =>
    intro k racc
    simp only [List.cons_append, ballsRev]
    cases ballForce (ballStepG P n WH centre radius taylorN (revGet racc k) op) with
    | none => rfl
    | some b =>
      dsimp only
      rw [ih]
      simp only [List.length_cons]
      rw [show k + 1 + ops.length = k + (ops.length + 1) by omega]

theorem ballsRev_extends (ops : List SlpOp) : ∀ (k : ℕ) (racc res : List (CC ℚ × ℚ)),
    ballsRev P n WH centre radius taylorN k racc ops = some res →
      ∃ new, res = new ++ racc ∧ new.length = ops.length := by
  induction ops with
  | nil =>
    intro k racc res h
    simp only [ballsRev, Option.some.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | cons op ops ih =>
    intro k racc res h
    simp only [ballsRev] at h
    cases hb : ballForce (ballStepG P n WH centre radius taylorN (revGet racc k) op) with
    | none => rw [hb] at h; exact absurd h (by simp)
    | some b =>
      rw [hb] at h
      dsimp only at h
      obtain ⟨new, hres, hlen⟩ := ih (k + 1) (b :: racc) res h
      exact ⟨new ++ [b], by simp [hres], by simp [hlen]⟩

/-- A chunk of the pass: from the accumulator `racc` (`k` balls), the operations `ops` produce
the new balls `new` (newest first). -/
def ballChunkOk (P n : ℕ) (WH : CertWeight) (centre radius : List ℚ) (taylorN : ℕ) (k : ℕ)
    (racc : List (CC ℚ × ℚ)) (ops : List SlpOp) (new : List (CC ℚ × ℚ)) : Bool :=
  match ballsRev P n WH centre radius taylorN k racc ops with
  | some res => ballsBeq (res.take ops.length) new
  | none => false

theorem ballsRev_of_chunkOk {k : ℕ} {racc : List (CC ℚ × ℚ)} {ops : List SlpOp}
    {new : List (CC ℚ × ℚ)} (h : ballChunkOk P n WH centre radius taylorN k racc ops new = true) :
    ballsRev P n WH centre radius taylorN k racc ops = some (new ++ racc) := by
  unfold ballChunkOk at h
  cases hr : ballsRev P n WH centre radius taylorN k racc ops with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some res =>
    rw [hr] at h
    obtain ⟨new', rfl, hlen⟩ := ballsRev_extends ops k racc res hr
    have := eq_of_ballsBeq h
    rw [← hlen, List.take_left] at this
    rw [this]

/-- One step of the chained pass. -/
theorem ballsRev_step {k k' : ℕ} {racc r₁ : List (CC ℚ × ℚ)} {o₁ o₂ : List SlpOp}
    (h₁ : ballsRev P n WH centre radius taylorN k racc o₁ = some r₁) (hk : k + o₁.length = k') :
    ballsRev P n WH centre radius taylorN k racc (o₁ ++ o₂) =
      ballsRev P n WH centre radius taylorN k' r₁ o₂ := by
  rw [ballsRev_append, h₁, Option.bind_some, hk]

/-- The landed pass of a program from the reversed pass. -/
theorem slpBalls_eq_of_rev {p : Slp} {res : List (CC ℚ × ℚ)}
    (h : ballsRev slpBallPrec n WH centre radius taylorN 0 [] p.ops = some res) :
    p.balls n WH centre radius taylorN = some res.reverse := by
  simp only [Slp.balls, ballsAux, List.length_nil, List.reverse_nil, h, Option.map_some]

end KAM.LG00Cert

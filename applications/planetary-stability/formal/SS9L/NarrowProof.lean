/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.NarrowRadial
public import SS9L.SymmetricProof

/-!
# Checked force residuals using the differentiated radial test
-/

public section
namespace SS9L.Narrow
open SS9 SS9.Bands SS9.Wide
open SS9L.Shared (Matrix grid_eq table_eq assembled_eq)
set_option exponentiation.threshold 2048

theorem le {x y : Word} (r : Same radix large x y) {d m n : ℕ}
    (h : Digits.le x 288 d m n = true) : y.le large d m n = true := by
  rw [Digits.le_eq (by decide : 0 < 288),digits] at h
  exact r.le narrow h

theorem positions_sound (p : Piece) (v w : Node) (h : positions p v w = true) :
    Shared.positions p v w = true := by
  simp only [positions,grid_eq,assembled_eq] at h
  simp only [Shared.positions,grid_eq,assembled_eq]
  refine Symmetric.realize fun i hi ↦ Symmetric.realize fun a ha ↦ ?_
  have t := every_at (every_at h i hi) a ha
  obtain ⟨clock,acc⟩ := Bool.and_eq_true_iff.mp t
  refine Bool.and_eq_true_iff.mpr ⟨clock,le ?_ acc⟩
  apply Same.minus
  · apply Same.assemble
    intro r s
    exact (Jet.weight p r s).same.times (Jet.position p r s a).same
  · exact (Same.raw ..).scale _

theorem entry_comm (p : Piece) (x : ℕ → Word) (s w : Word) (i j m a u : ℕ) :
    entry x s w (p.tide i j) j m a u = entry x s w (p.tide i j) j m u a := by
  simp only [entry,Symmetric.t_comm p i j a u,Symmetric.times_comm (x a) (x u),
    eq_comm (a := a) (b := u)]

theorem entry_sound {x y : ℕ → Word} {s w v z : Word}
    (diff : ∀ a, Same radix large (x a) (y a)) (r : Same radix large s v)
    (t : Same radix large w z) {tide : Matrix (List ℤ)} {j m a u : ℕ}
    (h : entry x s w tide j m a u = true) :
    let g := (Word.prep large (tide a u)).scale (2^64 : ℕ)
    let e := if a = u then v else Word.constant 0
    let num := e.minus (((y a).times (y u)).scale 3)
    ((v.times g).minus (num.times z)).le large (fine^3) m
      (if j = 9 then 10^22 else 10^20) = true := by
  unfold entry at h
  dsimp only
  apply le _ h
  apply Same.minus
  · exact r.times ((Same.raw ..).scale _)
  · apply Same.times _ t
    apply Same.minus _ (((diff a).times (diff u)).scale _)
    split
    · exact r
    · exact Same.constant ..

theorem edge_sound (p : Piece) (i j : ℕ)
    (h : edgeTest (Shared.dx (X p) i j) (Shared.dx (X' p) i j)
      (W p i j) (W' p i j) (p.tide i j) i j = true) : p.field i j = true := by
  have a := Jet.square (Jet.position p i j)
  have b := Jet.weight p i j
  unfold edgeTest at h
  obtain ⟨inner,terms⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dom,rad⟩ := Bool.and_eq_true_iff.mp inner
  obtain ⟨bounds,hs,hw,allow⟩ := distances_sound a.same b.same dom
  rw [allow] at rad terms
  have ok := radial_sound a b hs hw rad
  have t := Symmetric.triangle_sound (entry_comm p _ _ _ i j _) terms
  change Shared.edgeTest (p.dx i j) (p.W i j) (p.tide i j) i j = true
  unfold Shared.edgeTest
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bounds,ok⟩,?_⟩
  refine Symmetric.realize fun k hk ↦ Symmetric.realize fun l hl ↦ ?_
  exact entry_sound (fun a ↦ (Jet.position p i j a).same) a.same b.same
    (every_at (every_at t k hk) l hl)

theorem fields_sound (p : Piece) (h : fields p = true) : Shared.fields p = true := by
  rw [Shared.fields_eq]
  simp only [fields,grid_eq,table_eq] at h
  exact Symmetric.edges_sound (Symmetric.field_comm p) (fun i _ j _ _ ↦ edge_sound p i j) h

theorem correct : Correct verify := by
  intro p v w h
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  apply direct
  simp only [Shared.verify,Bool.and_eq_true]
  rw [Speed.columns_eq] at d
  exact ⟨⟨⟨a,positions_sound p v w b⟩,fields_sound p c⟩,d⟩

end SS9L.Narrow
end

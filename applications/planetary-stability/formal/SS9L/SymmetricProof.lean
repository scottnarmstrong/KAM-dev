/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Symmetric
public import SS9L.SpeedProof

/-!
# Symmetric reductions preserve the full force and derivative tests
-/

public section
namespace SS9L.Symmetric
open SS9 SS9.Bands SS9.Wide
open SS9L.Shared (Matrix grid_eq table_eq)

theorem realize {f : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = true) : every f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,h _ (Nat.lt_succ_self _),ih (fun i l ↦ h i (Nat.lt_succ_of_lt l))]
    rfl

theorem triangle_sound {f : Matrix Bool} (sym : ∀ i j, f i j = f j i)
    (h : triangle f = true) : every (fun a ↦ every (f a) 3) 3 = true := by
  have up : ∀ a < 3, ∀ u < 3, a ≤ u → f a u = true := by
    intro a ha u hu le
    have H := every_at (every_at h a ha) u hu
    simpa only [decide_eq_false (Nat.not_lt.mpr le),Bool.false_or] using H
  refine realize fun a ha ↦ realize fun u hu ↦ ?_
  by_cases le : a ≤ u
  · exact up a ha u hu le
  · rw [sym]
    exact up u hu a ha (by omega)

theorem edges_sound {f g : Matrix Bool} (sym : ∀ i < 9, ∀ j < 9, g i j = g j i)
    (lift : ∀ i < 9, ∀ j < 10, i < j → f i j = true → g i j = true)
    (h : edges f = true) :
    every (fun n ↦ n/10 == n%10 || g (n/10) (n%10)) 90 = true := by
  have up : ∀ i < 9, ∀ j < 10, i < j → g i j = true := by
    intro i hi j hj lt
    apply lift i hi j hj lt
    have H := every_at h (10*i+j) (by omega)
    simp only [show (10*i+j)/10 = i by omega,show (10*i+j)%10 = j by omega,
      decide_eq_false (Nat.not_le.mpr lt),Bool.false_or] at H
    exact H
  refine realize fun n hn ↦ ?_
  by_cases same : n/10 = n%10
  · simp [same]
  · suffices g (n/10) (n%10) = true by simp only [this,Bool.or_true]
    by_cases small : n/10 < n%10
    · exact up _ (by omega) _ (by omega) small
    · rw [sym _ (by omega) _ (by omega)]
      exact up _ (by omega) _ (by omega) (by omega)

theorem times_comm (v w : Word) : v.times w = w.times v := by
  simp only [Word.times,Int.mul_comm v.code,Nat.add_comm v.length,
    Nat.mul_assoc,Nat.mul_comm v.bound]

theorem symm_comm (a u : Nat) : symm a u = symm u a := by
  rw [symm,symm,Nat.min_comm a u,Nat.max_comm a u]

theorem t_comm (p : Piece) (i j a u : Nat) : p.tide i j a u = p.tide i j u a := by
  rw [Piece.tide,Piece.tide,symm_comm a u]

theorem entry_comm (p : Piece) (x : Nat → Word) (s w : Word) (i j m a u : Nat) :
    entry x s w (p.tide i j) j m a u = entry x s w (p.tide i j) j m u a := by
  simp only [entry,t_comm p i j a u,times_comm (x a) (x u),eq_comm (a := a) (b := u)]

theorem edge_sound (p : Piece) (i j : Nat)
    (h : edgeTest (p.dx i j) (p.W i j) (p.tide i j) i j = true) :
    p.field i j = true := by
  change Shared.edgeTest (p.dx i j) (p.W i j) (p.tide i j) i j = true
  rw [← Speed.edgeTest_eq]
  unfold edgeTest at h
  obtain ⟨clock,terms⟩ := Bool.and_eq_true_iff.mp h
  have t := triangle_sound (entry_comm p _ _ _ i j _) terms
  unfold entry at t
  unfold Speed.edgeTest
  exact Bool.and_eq_true_iff.mpr ⟨clock,t⟩

theorem edge_comm {i j : Nat} (hi : i < 9) (hj : j < 9) : edge i j = edge j i := by
  simp only [edge,Nat.ne_of_lt hi,Nat.ne_of_lt hj,ite_false,pair,
    Nat.min_comm i j,Nat.max_comm i j]

private theorem diff_times (x y u v : Word) :
    (x.minus y).times (u.minus v) = (y.minus x).times (v.minus u) := by
  have e : (x.code + -y.code) * (u.code + -v.code) =
      (y.code + -x.code) * (v.code + -u.code) := by
    rw [show y.code + -x.code = -(x.code + -y.code) by omega,
        show v.code + -u.code = -(u.code + -v.code) by omega,Int.neg_mul_neg]
  simp only [Word.minus,Word.plus,Word.neg,Word.times,e,Nat.max_comm x.length y.length,
    Nat.max_comm u.length v.length,Nat.add_comm x.bound y.bound,Nat.add_comm u.bound v.bound]

theorem field_comm (p : Piece) (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 9) :
    p.field i j = p.field j i := by
  have mul : ∀ a u, (p.dx i j a).times (p.dx i j u) =
      (p.dx j i a).times (p.dx j i u) := by
    intro a u
    simp only [Piece.dx,Nat.ne_of_lt hi,Nat.ne_of_lt hj,ite_false]
    exact diff_times ..
  simp only [Piece.field,Piece.domain,Piece.radialError,Piece.tideError,Piece.sq,
    Piece.tide,Piece.W,edge_comm hi hj,mul,Nat.ne_of_lt hi,Nat.ne_of_lt hj,ite_false]
  rfl

theorem fields_sound (p : Piece) (h : fields p = true) : Shared.fields p = true := by
  rw [Shared.fields_eq]
  simp only [fields,grid_eq,table_eq] at h
  exact edges_sound (field_comm p) (fun i _ j _ _ ↦ edge_sound p i j) h

theorem correct : Correct verify := by
  intro p v w h
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  apply direct
  simp only [Shared.verify,Bool.and_eq_true]
  rw [Speed.positions_eq] at b
  rw [Speed.columns_eq] at d
  exact ⟨⟨⟨a,b⟩,fields_sound p c⟩,d⟩

end SS9L.Symmetric
end

/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.BulkDigits

/-!
# Shared force tests imply the original differential bounds
-/
public section
namespace SS9L.Bulk
open SS9 SS9.Bands SS9.Wide
open SS9L.Shared (dx grid_eq table_eq assembled_eq)
set_option exponentiation.threshold 2048

variable {s w ds dw S W dS dW : Word}

theorem size (a : Covers s S) : Digits.size 288 s = Digits.size 288 S := by
  simp only [Digits.size,a.length,a.code]

theorem lower (a : Covers s S) : Digits.lower 288 s = Digits.lower 288 S := by
  simp only [Digits.lower,size a,a.code]

theorem distances (a : Covers s S) (b : Covers w W) {k j : ℕ}
    (h : Narrow.distances k j s w = true) : Narrow.distances k j S W = true := by
  simp only [Narrow.distances,lower b,size a,a.code,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨x,y⟩,z⟩,r⟩,t⟩,u⟩,v⟩ := h
  exact ⟨⟨⟨⟨⟨⟨a.bound.trans_lt x,b.bound.trans_lt y⟩,z⟩,r⟩,t⟩,u⟩,v⟩

theorem blank (a : Covers s S) : Covers (Narrow.blank s) (Narrow.blank S) :=
  ⟨rfl,a.length,a.bound⟩

theorem radial (a : Covers s S) (b : Covers w W) (c : Covers ds dS) (d : Covers dw dW)
    {m k : ℕ} (h : Narrow.radialCheck s w ds dw m k = true) :
    Narrow.radialCheck S W dS dW m k = true := by
  have v : Covers (Narrow.slope s w ds dw) (Narrow.slope S W dS dW) :=
    ((c.times b).scale _).plus ((a.times d).scale _)
  have f : Covers (Shared.radial (Narrow.blank s) (Narrow.blank w))
      (Shared.radial (Narrow.blank S) (Narrow.blank W)) := by
    have r := blank a
    have t := blank b
    exact ((((r.times r).times r).times (t.times t)).scale _).minus (Covers.refl _)
  have zero : Narrow.initialError s w = Narrow.initialError S W := by
    simp only [Narrow.initialError,a.code,b.code]
  simp only [Narrow.radialCheck,zero,size a,size b,size v,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨f.bound.trans_lt h.1.1,v.bound.trans_lt h.1.2⟩,h.2⟩

theorem entry_sound {x X : ℕ → Word} (p : Piece)
    (u : ∀ a, Covers (x a) (X a)) (a : Covers s S) (b : Covers w W) (i j m r t : ℕ)
    (h : entry p x s w i j m r t = true) :
    Narrow.entry X S W (p.tide i j) j m r t = true := by
  simp only [entry,Mask.tide_eq] at h
  unfold Narrow.entry
  refine Covers.le (a.times ?_ |>.minus ?_) h
  · exact (Tidal.pack_ok (by decide : 2*Narrow.radix = 2^576) (by decide) _).scale _
  · refine (Covers.minus ?_ (((u r).times (u t)).scale 3)).times b
    split
    · exact a
    · exact Covers.refl _

theorem form (p : Piece) (x y : ℕ → Word) (w dw : Word) (i j : ℕ) :
    edgeTest p x y w dw i j =
      let m := 1 + (Digits.lower 288 (Narrow.sq x)).toNat / Wide.fine^2
      Narrow.distances (edge i j) j (Narrow.sq x) w &&
      Narrow.radialCheck (Narrow.sq x) w (Narrow.dsq x y) dw m (if j = 9 then 10^41 else 10^39) &&
      Symmetric.triangle (entry p x (Narrow.sq x) w i j m) := by
  simp only [edgeTest,Narrow.distances,Narrow.radialCheck,Digits.lower,
    show (2^(2*288-1):ℕ) = Narrow.radix by decide]

theorem edge_sound {x X y Y : ℕ → Word} (p : Piece)
    (u : ∀ a, Covers (x a) (X a)) (v : ∀ a, Covers (y a) (Y a))
    (b : Covers w W) (d : Covers dw dW) (i j : ℕ)
    (h : edgeTest p x y w dw i j = true) : Narrow.edgeTest X Y W dW (p.tide i j) i j = true := by
  have a : Covers (Narrow.sq x) (Narrow.sq X) := Covers.sum (fun k ↦ (u k).times (u k)) 3
  have c : Covers (Narrow.dsq x y) (Narrow.dsq X Y) :=
    (Covers.sum (fun k ↦ (u k).times (v k)) 3).scale _
  let m := 1 + (Digits.lower 288 (Narrow.sq x)).toNat / Wide.fine^2
  rw [form] at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₁
  simp only [Narrow.edgeTest,← lower a,Bool.and_eq_true]
  refine ⟨⟨distances a b h₃,radial a b c d h₄⟩,?_⟩
  apply Symmetric.realize
  intro r hr
  apply Symmetric.realize
  intro t ht
  have e := every_at (every_at h₂ r hr) t ht
  rw [Bool.or_eq_true] at e ⊢
  exact Or.imp_right (entry_sound p u a b i j m r t) e

def X (p : Piece) (i a : ℕ) := (pos p i a).value
def Y (p : Piece) (i a : ℕ) := (pos p i a).slope

theorem x_ok (p : Piece) (i a : ℕ) : Covers (X p i a) (Narrow.X p i a) :=
  (read_ok (n := 68) (by decide) _).1

theorem y_ok (p : Piece) (i a : ℕ) : Covers (Y p i a) (Narrow.X' p i a) :=
  (read_ok (n := 68) (by decide) _).2

theorem w_ok (p : Piece) (i j : ℕ) : Covers (weightAt p (edge i j)).value (Narrow.W p i j) :=
  (read_ok (n := 66) (by decide) _).1

theorem dw_ok (p : Piece) (i j : ℕ) :
    Covers (weightAt p (edge i j)).slope (Narrow.W' p i j) :=
  (read_ok (n := 66) (by decide) _).2

theorem forces_sound (p : Piece) (v w : Node) (h : forces p v w = true) :
    Narrow.positions p v w = true ∧ Narrow.fields p = true := by
  simp only [forces,grid_eq,table_eq,Bool.and_eq_true] at h
  obtain ⟨nominal,fields⟩ := h
  constructor
  · simp only [positions,assembled_eq,Bits.pos_eq,Bits.pack_fine,Mask.acceleration_eq] at nominal
    simp only [Narrow.positions,grid_eq,assembled_eq]
    refine Symmetric.realize fun i hi ↦ Symmetric.realize fun a ha ↦ ?_
    obtain ⟨clock,acc⟩ := Bool.and_eq_true_iff.mp (every_at (every_at nominal i hi) a ha)
    refine Bool.and_eq_true_iff.mpr ⟨clock,Covers.le (Covers.minus ?_ (Covers.refl _)) acc⟩
    exact Covers.assemble (fun r t ↦ (w_ok p r t).times (Covers.dx (x_ok p) r t a)) i
  · simp only [Narrow.fields,grid_eq,table_eq]
    apply Symmetric.realize
    intro k hk
    have e := every_at fields k hk
    rw [Bool.or_eq_true] at e ⊢
    exact Or.imp_right (edge_sound p (Covers.dx (x_ok p) (k/10) (k%10))
      (Covers.dx (y_ok p) (k/10) (k%10)) (w_ok p _ _) (dw_ok p _ _) _ _) e

theorem correct : NextCorrect test := by
  intro p v w left h
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨nom,fields⟩ := forces_sound p v w h.1.2
  apply Raw.correct p v w left
  simp only [Raw.test,Bits.positions_eq,Bits.fields_eq,Bool.and_eq_true]
  exact ⟨⟨⟨h.1.1,nom⟩,fields⟩,h.2⟩

end SS9L.Bulk
end

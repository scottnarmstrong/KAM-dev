/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Tabulated
public import SS9L.SizeRead

/-!
# Independent annual samples

Decode each numerical point to a dyadic state with an exact equality
check. Apply the actual production energy predicate and check all
45 positions. Batch sizes are chosen by the driver. The result
concerns the encoded states alone.
-/
@[expose] public section
namespace SS9L.Anniversaries
open SS9 SS9.Bands
open SS9.Wide (Node)
open Recorded (Table value take finite stack)

def read (s : ByteArray) : Table := fun i j ↦ take s (11*(55*i+j)) 11 0

def dyadic (w : Nat) : Int :=
  let v := value w
  (v.num * 2^160) / v.den

def assemble (r : Nat → Nat) : Node :=
  let a := Array.ofFn (n := 54) fun i ↦ dyadic (r (i.val+1))
  ⟨fun k ↦ a[k]?.getD 0, fun _ ↦ 0, fun _ ↦ 0⟩

def exactWord (r : Nat → Nat) (v : Node) (k : Nat) : Prop :=
  finite (r (k+1)) = true ∧ value (r (k+1)) = (v.state k : Rat) / 2^160

instance (r : Nat → Nat) (v : Node) (k : Nat) : Decidable (exactWord r v k) := by
  unfold exactWord
  infer_instance

def component (v : Node) (i j : Nat) : Int :=
  if i < 9 then v.state (i*3+j) else 0

def separation (v : Node) (i j : Nat) : Int :=
  (component v i 0 - component v j 0)^2 + (component v i 1 - component v j 1)^2 +
    (component v i 2 - component v j 2)^2

/-- The first nine pairs involve the Sun. The other pairs are in
lexicographic order, ending with Neptune and Pluto. -/
def index (i j : Nat) := 9 + (i*(17-i))/2 + (j-i-1)

def clear (v : Node) (k i j : Nat) : Prop :=
  let d := separation v i j * 10^12
  ((low k:Int)+5000)^2 * 2^320 < d ∧ d < ((high k:Int)-5000)^2 * 2^320

instance (v : Node) (k i j : Nat) : Decidable (clear v k i j) := by
  unfold clear
  infer_instance

def prograde (v : Node) (i : Nat) : Prop :=
  v.state (3*i) * v.state (27+3*i+1) > v.state (3*i+1) * v.state (27+3*i)

instance (v : Node) (i : Nat) : Decidable (prograde v i) := by
  unfold prograde
  infer_instance

def outside (r : Nat → Nat) : Bool :=
  let v := assemble r
  decide (separation v 7 9 < separation v 8 9)

def sample (r : Nat → Nat) (y : Nat) : Bool :=
  let v := assemble r
  finite (r 0) && decide (value (r 0) = 256 * (y:Rat)) &&
  every (fun k ↦ decide (exactWord r v k)) 54 &&
  AxisRead.test v && decide (separation v 7 9 ≠ separation v 8 9) &&
  decide (y = 0 → outside r = true) &&
  every (fun i ↦ decide (prograde v i) && decide (clear v i i 9) &&
    every (fun j ↦ decide (i < j → clear v (index i j) i j)) 9) 9

structure Safe (r : Nat → Nat) (y : Nat) : Prop where
  stamp : finite (r 0) = true
  date : value (r 0) = 256 * (y:Rat)
  components : ∀ k < 54, exactWord r (assemble r) k
  test : AxisRead.test (assemble r) = true
  distinct : separation (assemble r) 7 9 ≠ separation (assemble r) 8 9
  initial : y = 0 → outside r = true
  direction : ∀ i < 9, prograde (assemble r) i
  radius : ∀ i < 9, clear (assemble r) i i 9
  pair : ∀ i j, i < j → j < 9 → clear (assemble r) (index i j) i j

theorem correct {r : Nat → Nat} {y : Nat} (h : sample r y = true) : Safe r y := by
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨clk,dt⟩,words⟩,sizes⟩,ne⟩,start⟩,all⟩ := h
  have H (i : Nat) (hi : i < 9) := every_at all i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H
  exact ⟨clk,dt,fun k hk ↦ of_decide_eq_true (every_at words k hk),sizes,ne,start,
    fun i hi ↦ (H i hi).1.1,fun i hi ↦ (H i hi).1.2,
    fun i j ij hj ↦ of_decide_eq_true (every_at (H i (by omega)).2 j hj) ij⟩

/-- The state before the first sample consists of the previous
radial order and the number of changes already observed. -/
def update (r : Nat → Nat) (s : Bool × Nat) : Bool × Nat :=
  let u := outside r
  (u,s.2 + if s.1 = u then 0 else 1)

def scan (a : Table) (i : Nat) (s : Bool × Nat) : Nat → Bool × Nat
  | 0 => s
  | k+1 => update (a (i+k)) (scan a i s k)

def group (a : Table) (t i n : Nat) (x y : Bool × Nat) : Bool :=
  every (fun k ↦ sample (a (i+k)) (t+(i+k))) n && decide (scan a i x n = y)

structure Part (a : Table) (t i n : Nat) (x y : Bool × Nat) : Prop where
  rows : ∀ j, i ≤ j → j < i+n → Safe (a j) (t+j)
  counted : scan a i x n = y

abbrev Run (a : Table) (t n : Nat) (x y : Bool × Nat) := Part a t 0 n x y

variable {a b d : Table} {t i j m n : Nat} {x y z : Bool × Nat}

theorem batch (a : Table) (t i n : Nat) (x y : Bool × Nat) (h : group a t i n x y = true) :
    Part a t i n x y := by
  obtain ⟨ok,w⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,of_decide_eq_true w⟩
  intro j lo hi
  have H := every_at ok (j-i) (by omega)
  rw [Nat.add_sub_of_le lo] at H
  exact correct H

theorem scan_split (a : Table) (i m n : Nat) (x : Bool × Nat) :
    scan a i x (m+n) = scan a (i+m) (scan a i x m) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,scan,ih,scan,Nat.add_assoc]

theorem scan_eq (p : ∀ k < n, a (i+k) = b (j+k)) :
    scan a i x n = scan b j x n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [scan,scan,p k (by omega),ih (fun l hl ↦ p l (by omega))]

theorem pair (l : Part a t i m x y) (r : Part a t (i+m) n y z) :
    Part a t i (m+n) x z := by
  constructor
  · intro j lo hi
    exact if h : j < i+m then l.rows j lo h else r.rows j (by omega) (by omega)
  · rw [scan_split,l.counted,r.counted]

theorem join (l : Run a t m x y) (r : Run b (t+m) n y z) :
    Run (stack a b m) t (m+n) x z := by
  constructor
  · intro k _ h
    by_cases small : k < m
    · simpa only [stack,ite_eq_left small] using l.rows k (by omega) (by omega)
    · simp only [stack,ite_eq_right small]
      rw [show t+k = t+m+(k-m) by omega]
      exact r.rows (k-m) (by omega) (by omega)
  · have L : scan (stack a b m) 0 x m = scan a 0 x m := by
      apply scan_eq
      intro k hk
      simp only [stack,Nat.zero_add,ite_eq_left hk]
    have R : scan (stack a b m) m y n = scan b 0 y n := by
      apply scan_eq
      intro k hk
      simp only [stack,ite_eq_right (show ¬m+k<m by omega),Nat.add_sub_cancel_left,Nat.zero_add]
    rw [scan_split,L,l.counted,Nat.zero_add,R,r.counted]

end SS9L.Anniversaries
end

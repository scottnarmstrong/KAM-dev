/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.CoefficientList
public import K47N.Covers
import Mathlib.Tactic.Ring

/-!
# Exact agreement of the packed reader with every variation polynomial
-/

public section
namespace K47N.Spread
open K47.Packed
set_option exponentiation.threshold 2048

structure Matches (j : ℕ) (r : Data) (u : List ℤ) : Prop where
  word : Covers r.y (Word.prep small u)
  accel : Covers r.ddl (Word.prep small (deriv j (deriv j u)))
  start : r.start = head u
  speed : r.speed = head (deriv j u)
  stop : r.stop = total u
  finish : r.finish = total (deriv j u)

theorem Matches.connection {j : ℕ} {r : Data} {u : List ℤ} (h : Matches j r u)
    (v w : ℕ → ℤ) (i : ℕ) :
    Spread.connection r v w i = K47.Packed.connection j u v w i := by
  simp only [Spread.connection,K47.Packed.connection,h.start,h.speed,h.stop,h.finish]

private theorem read_digits {f : ℕ → ℕ} (j : ℕ) (lf : ∀ i, f i < 2^112) (r : Data)
    (hr : r = ⟨⟨(place 39 320 f:ℤ)-baseline 39 320 bound,39,bound⟩,
      ⟨((((place 39 320 (second f) >>> 640):ℕ):ℤ)-((adjust 39 320 bound >>> 640):ℕ))*(j*j:ℕ),
        37,bound*(39*j)^2⟩,
      ((place 39 320 f &&& (2^320-1):ℕ):ℤ)-bound,
      ((((place 39 320 f >>> 320) &&& (2^320-1):ℕ):ℤ)-bound)*j,
      ((place 39 320 f % (2^320-1):ℕ):ℤ)-39*bound,
      (((place 39 320 (weighted f) % (2^320-1):ℕ):ℤ)-741*bound)*j⟩) :
    Matches j r (build 39 (signed bound f)) := by
  have large (i : ℕ) : f i < 2^320 := (lf i).trans (by decide)
  have short (i : ℕ) (_ : i < 39) : (signed bound f i).natAbs ≤ bound := by
    have e : f i < 2*bound := lf i
    unfold signed
    omega
  have B : 2*small = 2^320 := by decide
  have sf := series_bound (n := 39) (b := 2^112) (fun i _ ↦ (lf i).le)
  have wf := series_bound (n := 39) (f := weighted f) (b := 39*2^112)
    (fun i hi ↦ Nat.mul_le_mul hi.le (lf i).le)
  have lo : series f 39 < 2^320-1 := sf.trans_lt (by decide)
  have up : series (weighted f) 39 < 2^320-1 := wf.trans_lt (by decide)
  subst r
  constructor
  · refine ⟨?_,(length _ _ _).symm,digit_bound _ short⟩
    exact (centered B (by decide) 39 bound f).symm
  · refine ⟨?_,?_,ddl_bound (n := 37) _ j short⟩
    · exact (ddl_code B 37 bound j f).symm
    · rw [second_deriv j 37]
      exact (length _ _ _).symm
  · dsimp only
    rw [place_and (n := 38) (large 0)]
    rfl
  · dsimp only
    rw [place_div (n := 38) (large 0),
      place_and (n := 37) (show shift f 0 < 2^320 from large 1),deriv_eq j 38]
    change ((f 1:ℤ)-bound)*j = ((f 1:ℤ)-bound)*((1:ℕ):ℤ)*j
    rw [Nat.cast_one,mul_one]
  · dsimp only
    rw [total_signed,sum_mod (by decide : 1 < 2^320),Nat.mod_eq_of_lt lo,
      show series (fun _ ↦ bound) 39 = 39*bound by decide,Nat.cast_mul,Nat.cast_ofNat]
  · dsimp only
    rw [total_speed 38,sum_mod (by decide : 1 < 2^320),Nat.mod_eq_of_lt up,
      show series (weighted (fun _ ↦ bound)) 39 = 741*bound by decide,Nat.cast_mul,Nat.cast_ofNat]

theorem read_eq (j : ℕ) (x : ℤ) : Matches j (read j x) (unpack bound 39 x) := by
  let f := digits bound x
  have raw (i : ℕ) : f i < 2^112 := bounded (by decide : 2*bound = 2^112) x i
  have main (i : ℕ) (_ : i < 39) : f i < 2^320 := (raw i).trans (by decide)
  have slope (i : ℕ) (hi : i < 39) : weighted f i < 2^320 :=
    (Nat.mul_le_mul hi.le (raw i).le).trans_lt (by decide : 39*2^112 < 2^320)
  rw [unpack_eq (by decide : 0 < bound)]
  apply read_digits j raw
  have w : wide 39 112 320 (input 39 112 x) = place 39 320 f := by
    rw [input_eq (by decide : 0 < 112)]
    exact wide_eq (by decide) (by decide) (fun i _ ↦ raw i)
  simp only [read,w,moment_eq (by decide : 39 ≤ 64) main,
    moment_eq (by decide : 39 ≤ 64) slope,second_eq]

end K47N.Spread
end

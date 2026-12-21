/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Speed

/-! Value and velocity tests with a single packed trajectory polynomial. -/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUPacked SJSUWords

theorem ends_eq (w b n : Nat) (p : SJSUWords.Table) (u v : Point) (h : b ≤ w)
    (hx : 4^(n+2)*((n+2)*2^b) ≤ radix w)
    (hy : 4^(n+1)*((n+2)*((n+2)*2^b)) ≤ radix w) :
    meeting (rows w b (n+2) p) (n+1) b u v = ends w b (n+2) p u v := by
  unfold meeting ends
  apply congrArg all3
  funext i
  apply congrArg all2
  funext a
  let c := coeffs w b (n+2) (p i a)
  have hc : SJSUPacked.checked c (n+1) b = true := coeffs_checked h _ _
  obtain ⟨len,sz⟩ := all_size c hc
  obtain ⟨dlen,dsz⟩ := derivative_size len
  have ha : 4^c.length * size c ≤ radix w := by
    rw [len]
    exact (Nat.mul_le_mul_left _ sz).trans hx
  have hb : 4^(derivative c).length * size (derivative c) ≤ radix w := by
    rw [dlen]
    exact (Nat.mul_le_mul_left _ (dsz.trans (Nat.mul_le_mul_left _ sz))).trans hy
  have eq : (derivative c).length = c.length-1 := by rw [len,dlen]; omega
  simp only [rows,show coeffs w b (n+2) (p i a) = c from rfl,hc,
    ← endpoint_eq w c _ ha,← speed_eq w c _ ha hb eq,len]
  simp only [c,first h,second h,coeffs_value h,Bool.true_and]
  rfl

theorem join_eq (d : Input) (u v : Vertex) : joins d u v = join d u v := by
  rw [← joins_eq]
  unfold meet join Input.read
  rw [ends_eq 543 165 73 _ _ _ (by decide) (by decide +kernel) (by decide +kernel)]
  apply congrArg (Bool.and _)
  apply congrArg all12
  funext j
  rw [ends_eq 383 99 43 _ _ _ (by decide) (by decide +kernel) (by decide +kernel)]

end SJSUFast

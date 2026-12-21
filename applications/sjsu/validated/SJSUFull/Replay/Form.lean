/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Length

/-! Arithmetic with expressions that encode the same coefficients at every base. -/

public section
namespace SJSUReplay
open SJSUPacked

@[expose] def Form (f : Nat → Int) (n b : Nat) : Prop :=
  ∃ xs : List Int, (∀ w, f w = encode w xs) ∧ xs.length = n+1 ∧ size xs ≤ b

namespace Form

variable {f g : Nat → Int} {n m b c : Nat} {xs : List Int}

theorem of_checked (h : checked xs n b = true) :
    Form (fun w => encode w xs) n ((n+1)*2^b) :=
  ⟨xs,fun _ => rfl,(all_size xs h).1,(all_size xs h).2⟩

theorem once (h : checked xs (n+1) b = true) :
    Form (fun w => encode w (derivative xs)) n ((n+2)*((n+2)*2^b)) := by
  have hh := all_size xs h
  have hd := derivative_size hh.1
  exact ⟨_,fun _ => rfl,hd.1,hd.2.trans (Nat.mul_le_mul_left _ hh.2)⟩

theorem twice (h : checked xs (n+2) b = true) :
    Form (fun w => encode w (derivative (derivative xs))) n ((n+2)*((n+3)*((n+3)*2^b))) := by
  have hh := all_size xs h
  have hd := derivative_size hh.1
  have hdd := derivative_size hd.1
  exact ⟨_,fun _ => rfl,hdd.1,hdd.2.trans (Nat.mul_le_mul_left _
    (hd.2.trans (Nat.mul_le_mul_left _ hh.2)))⟩

theorem cap (hf : Form f n b) (h : b ≤ c) : Form f n c := by
  obtain ⟨xs,hx,hn,hb⟩ := hf
  exact ⟨xs,hx,hn,hb.trans h⟩

theorem add (hf : Form f n b) (hg : Form g m c) :
    Form (fun w => f w + g w) (max n m) (b+c) := by
  obtain ⟨xs,hx,hn,hb⟩ := hf
  obtain ⟨ys,hy,hm,hc⟩ := hg
  refine ⟨plus xs ys,fun w => ?_,?_,(plus_size _ _).trans (Nat.add_le_add hb hc)⟩
  · simp only [encode_plus,hx,hy]
  rw [plus_length,hn,hm]
  omega

theorem mul (hf : Form f n b) (hg : Form g m c) :
    Form (fun w => f w * g w) (n+m) (b*c) := by
  obtain ⟨xs,hx,hn,hb⟩ := hf
  obtain ⟨ys,hy,hm,hc⟩ := hg
  refine ⟨conv xs ys,fun w => ?_,conv_length _ _ hn hm,
    (conv_size _ _).trans (Nat.mul_le_mul hb hc)⟩
  simp only [encode_conv,hx,hy]

theorem times (hf : Form f n b) (a : Int) :
    Form (fun w => a * f w) n (a.natAbs*b) := by
  obtain ⟨xs,hx,hn,hb⟩ := hf
  refine ⟨scale a xs,fun w => ?_,?_,?_⟩
  · simp only [encode_scale,hx]
  · rw [scale_length,hn]
  rw [scale_size]
  exact Nat.mul_le_mul_left _ hb

theorem byConst (hf : Form f n b) (a : Int) (ha : a.natAbs ≤ c) :
    Form (fun w => f w * a) n (b*c) := by
  have h := (hf.times a).cap (Nat.mul_le_mul_right _ ha)
  simpa only [Int.mul_comm a,Nat.mul_comm c] using h

theorem neg (hf : Form f n b) : Form (fun w => -f w) n b := by
  simpa using hf.times (-1)

theorem sub (hf : Form f n b) (hg : Form g m c) :
    Form (fun w => f w - g w) (max n m) (b+c) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem promote (hf : Form f n b) (r : Nat) :
    Form (fun w => f w * 2^r) n (b*2^r) := by
  apply hf.byConst
  rw [Int.natAbs_pow]
  exact le_rfl

theorem half_mono {l w : Nat} (h : l ≤ w) : Radix.half l ≤ Radix.half w :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem transfer (hf : Form f n b) {w e num den : Nat} (hc : b < Radix.half w)
    (hw : w ≤ 895) (h : SJSUReplay.weighted w (f w) n e num den = true) :
    SJSUPacked.weighted (f 895) n e num den = true := by
  obtain ⟨xs,hx,hn,hb⟩ := hf
  have l := lt_of_le_of_lt hb hc
  have r : size xs < Radix.half 895 :=
    lt_of_lt_of_le l (half_mono hw)
  rw [weighted_eq,hx,← hn,same_total xs l r,total_eq] at h
  rwa [SJSUPacked.weighted,hx,← hn]

end Form
end SJSUReplay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Recorded
public import SJSUFull.Replay.RestartResult
public import SJSUFull.Fast.Result

/-! Joining segments and polynomial lists without new arithmetic tests. -/

public section
noncomputable section
namespace SJSUShift.Recorded
open SJSUReplay SJSUReplay.Method
variable {α : Type} {a : Method α} {x y : ℕ → α} {m n : ℕ}

theorem accepted (h : a.Accepted x y m) (hp : 0 < m) (hm : m ≤ 400)
    (hn : 0 < n) (span : n ≤ 400000) :
    Family (2500*m) n (2/10^22) := by
  have p := of_blocks hp h.forward
  have q := of_blocks hp h.backward
  rw [show 10000*m = 4*(2500*m) by omega] at p q
  exact both p q (by omega) (by omega) hn span

theorem reflexive (z : Vertex) : nearby z z = true := by
  have he : (fun i ↦ decide ((z.z i-z.z i).natAbs ≤ 2^56) &&
      all12 fun j ↦ decide ((z.f i j-z.f i j).natAbs ≤ 2^56)) = fun _ ↦ true := by
    funext i
    simp [all12,all2,all3]
  rw [nearby,he]
  rfl

theorem single {rev : Bool} {z : α} (h : a.Prefix rev m z) :
    Restarted (a.series z) rev m := by
  refine ⟨h.first,?_⟩
  intro i hi
  have hh := h.at_step i hi
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at hh
  refine ⟨hh.1.1.1,hh.1.1.2,vertex_pass hh.1.2,_,hh.2,?_⟩
  split
  · exact reflexive _
  · rfl

theorem lists {T : ℕ} (ht : 0 < T) (small : 4*T ≤ 10000)
    (hn : 0 < n) (span : n ≤ 400000)
    (h : SJSUWords.Path SJSUFast.check false (4*T))
    (g : SJSUWords.Path SJSUFast.check true (4*T)) :
    Family T n (2/10^22) := by
  obtain ⟨_,p⟩ := h.prefix SJSUWords.Input.read SJSUFast.accept_eq small
  obtain ⟨_,q⟩ := g.prefix SJSUWords.Input.read SJSUFast.accept_eq small
  exact both (single p) (single q) ht (by omega) hn span

end SJSUShift.Recorded
end

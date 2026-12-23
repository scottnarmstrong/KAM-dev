/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Bulk
public import SS9L.Route
public import SS9L.SizePath

/-!
# Feasibility tests of separate local trajectories

The conclusion of a test has an existential endpoint and no connection
to the other samples. The contiguous proof uses paired endpoints.
-/
@[expose] public section
namespace SS9L.Sample
open SS9.Wide

def test (count duration : Nat) (s : ByteArray) : Bool :=
  let (v,c) := Read.node (Read.start s)
  Shared.frame v && scan Bulk.test none count (2*duration) v c

theorem path {count duration : Nat} {s : ByteArray} (ok : NextCorrect Bulk.test)
    (h : test count duration s = true) :
    ∃ w, Path (Read.node (Read.start s)).1 w count (2*duration) := by
  obtain ⟨v,c,e⟩ : ∃ v c, Read.node (Read.start s) = (v,c) := ⟨_,_,rfl⟩
  simp only [test,e,Bool.and_eq_true] at h
  obtain ⟨w,g,_⟩ := scan_next ok h.1 h.2
  rw [e]
  exact ⟨w,g⟩

def richer (count duration : Nat) (s : ByteArray) : Bool :=
  let (v,c) := Read.node (Read.start s)
  Shared.frame v && scan Size.test none count (2*duration) v c

theorem sampled {count duration : Nat} {s : ByteArray} (ok : NextCorrect Bulk.test)
    (h : richer count duration s = true) :
    ∃ w, Size.Sampled (Read.node (Read.start s)).1 w count (2*duration) := by
  obtain ⟨v,c,e⟩ : ∃ v c, Read.node (Read.start s) = (v,c) := ⟨_,_,rfl⟩
  simp only [richer,e,Bool.and_eq_true] at h
  obtain ⟨w,g,_⟩ := Size.checked ok h.1 h.2
  rw [e]
  exact ⟨w,g⟩

end SS9L.Sample
end

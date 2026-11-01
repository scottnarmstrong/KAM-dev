/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Block

/-!
# The packed norm with a balanced weight table, and the blocks on it

The packed weighted norm `packNorm` (`Norm.lean`) multiplies the digit-wise absolute values by the
reversed weight table `weightRev`, built by `rowsPack`: one accumulator step per row, so the kernel
creates and keeps one intermediate per row, of growing size. At the HD 11964 worst cell's window
(561 rows of 81 slots of 352 bits) that is about 2 GB of kernel memory and 1.3 s per process
(measured, `HD-LAYER.md`).

Here the same table is one product of two balanced packings:
`rowsPack w s₀ C rs = natPack (w s₀) rs · C` (`rowsPack_eq_mul`), with `natPack` evaluated by
halving (`natPackB`). `weightRevB = weightRev`,
hence `packNormB = packNorm` and `pnormB = pnorm`, and every block below equals its `Block.lean`
twin (`…_eq`): its soundness is the twin's. Nothing in `KAM/CertificateSharp/Packed/` changes.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

/-! ### The balanced table -/

/-- Balanced `natPack` (`fuel` halving levels, then the accumulator on at most 16 digits). -/
def natPackB (w : ℕ) : ℕ → List ℕ → ℕ
  | 0, es => natPack w es
  | f + 1, es =>
    if es.length ≤ 16 then natPack w es
    else natPackB w f (es.take (es.length / 2)) +
      2 ^ (w * (es.length / 2)) * natPackB w f (es.drop (es.length / 2))

theorem natPackB_eq (w : ℕ) : ∀ (f : ℕ) (es : List ℕ), natPackB w f es = natPack w es
  | 0, es => rfl
  | f + 1, es => by
    rw [natPackB]
    split_ifs with h
    · rfl
    · have hk : (es.take (es.length / 2)).length = es.length / 2 :=
        List.length_take_of_le (Nat.div_le_self _ _)
      conv_rhs => rw [← List.take_append_drop (es.length / 2) es]
      rw [natPack_append, hk, natPackB_eq w f, natPackB_eq w f]

theorem rowsPack_eq_mul (w s0 C : ℕ) : ∀ rs : List ℕ, rowsPack w s0 C rs = natPack (w * s0) rs * C
  | [] => by simp [rowsPack, natPack_nil]
  | r :: rs => by
    rw [rowsPack, rowsPack_eq_mul w s0 C rs, natPack_cons, Nat.shiftLeft_eq]
    ring

/-- The reversed weight table as one product of two balanced packings. -/
def weightRevB (W : CertWeight) (q : ℕ) (L : PackLayout) : ℕ :=
  natPackB (L.width * L.stride.getD 0 0) 64 (rowsRev W q L) *
    natPackB L.width 64 (colsRev W q L)

theorem weightRevB_eq (W : CertWeight) (q : ℕ) (L : PackLayout) :
    weightRevB W q L = weightRev W q L := by
  unfold weightRevB weightRev
  rw [natPackB_eq, natPackB_eq, rowsPack_eq_mul]

/-- `packNorm` on the balanced table. -/
def packNormB (W : CertWeight) (q l : ℕ) (L : PackLayout) (Z : ℤ) : ℕ :=
  ((packAbs L.width L.denseLen l Z * weightRevB W q L) >>>
    (L.width * (L.dims.getD 0 0 * L.stride.getD 0 0 - 1))) &&& (2 ^ L.width - 1)

theorem packNormB_eq (W : CertWeight) (q l : ℕ) (L : PackLayout) (Z : ℤ) :
    packNormB W q l L Z = packNorm W q l L Z := by
  unfold packNormB packNorm
  rw [weightRevB_eq]

/-- `pcNorm` on the balanced table. -/
def pcNormB (W : CertWeight) (q l : ℕ) (L : PackLayout) (x : PC) : ℕ :=
  packNormB W q l L x.re + packNormB W q l L x.im

theorem pcNormB_eq (W : CertWeight) (q l : ℕ) (L : PackLayout) (x : PC) :
    pcNormB W q l L x = pcNorm W q l L x := by
  unfold pcNormB pcNorm
  rw [packNormB_eq, packNormB_eq]

section Defs

variable {α : Type} [CertArith α] (n : ℕ) (W : CertWeight) (jb : JBook)

/-- `pnorm` on the balanced table. -/
def pnormB (W : CertWeight) (q l : ℕ) (L : PackLayout) (e : ℕ) (x : PC) : α :=
  ofRatUp ((pcNormB W q l L x : ℚ) / 2 ^ (e + 2 * q))

theorem pnormB_eq (W : CertWeight) (q l : ℕ) (L : PackLayout) (e : ℕ) (x : PC) :
    (pnormB W q l L e x : α) = pnorm W q l L e x := by
  unfold pnormB pnorm
  rw [pcNormB_eq]

/-! ### The blocks on the balanced table -/

/-- `jRedW` on the balanced table. -/
def jRedWB (A e : ℕ) (x : PC) (r : α) (eT : ℕ) : Option (JNode α) :=
  if A ≤ jb.aW ∧ eT < e ∧ e - eT ≤ jb.smax then
    if boxOk jb.Lb jb.lb (zPC jb.Lw.width jb.Lw.denseLen jb.ls (e - eT) (jb.Lb.stride.getD 0 0)
          (jb.Lb.dims.getD 0 0) (jb.Lb.dims.getD 1 0) jb.off x).re &&
        boxOk jb.Lb jb.lb (zPC jb.Lw.width jb.Lw.denseLen jb.ls (e - eT)
          (jb.Lb.stride.getD 0 0) (jb.Lb.dims.getD 0 0) (jb.Lb.dims.getD 1 0) jb.off x).im then
      some ⟨false, 2 ^ jb.lb, eT,
        zPC jb.Lw.width jb.Lw.denseLen jb.ls (e - eT) (jb.Lb.stride.getD 0 0)
          (jb.Lb.dims.getD 0 0) (jb.Lb.dims.getD 1 0) jb.off x,
        upAdd r (pnormB W jb.q jb.lr jb.Lw e (zRes n jb.Lb (e - eT) x
          (zPC jb.Lw.width jb.Lw.denseLen jb.ls (e - eT) (jb.Lb.stride.getD 0 0)
            (jb.Lb.dims.getD 0 0) (jb.Lb.dims.getD 1 0) jb.off x))),
        pnormB W jb.q jb.ln jb.Lb eT
          (zPC jb.Lw.width jb.Lw.denseLen jb.ls (e - eT) (jb.Lb.stride.getD 0 0)
            (jb.Lb.dims.getD 0 0) (jb.Lb.dims.getD 1 0) jb.off x)⟩
    else none
  else none

/-- `jRed` on the balanced table. -/
def jRedB (nd : JNode α) (eT : ℕ) : Option (JNode α) :=
  if nd.A ≤ jb.aB ∧ eT < nd.e ∧ nd.e - eT ≤ jb.smax then
    if boxOk (jLay jb nd.u) jb.lb (zPC (jLay jb nd.u).width (jLay jb nd.u).denseLen jb.lsb
          (nd.e - eT)
          ((jLay jb nd.u).stride.getD 0 0) ((jLay jb nd.u).dims.getD 0 0)
          ((jLay jb nd.u).dims.getD 1 0) 0 nd.x).re &&
        boxOk (jLay jb nd.u) jb.lb (zPC (jLay jb nd.u).width (jLay jb nd.u).denseLen jb.lsb
          (nd.e - eT) ((jLay jb nd.u).stride.getD 0 0) ((jLay jb nd.u).dims.getD 0 0)
          ((jLay jb nd.u).dims.getD 1 0) 0 nd.x).im then
      some ⟨nd.u, 2 ^ jb.lb, eT,
        zPC (jLay jb nd.u).width (jLay jb nd.u).denseLen jb.lsb (nd.e - eT)
          ((jLay jb nd.u).stride.getD 0 0) ((jLay jb nd.u).dims.getD 0 0)
          ((jLay jb nd.u).dims.getD 1 0) 0 nd.x,
        upAdd nd.r (pnormB W jb.q (jRedL jb nd.u) (jLay jb nd.u) nd.e
          (zRes n jb.LU0 (nd.e - eT) nd.x
            (zPC (jLay jb nd.u).width (jLay jb nd.u).denseLen jb.lsb (nd.e - eT)
              ((jLay jb nd.u).stride.getD 0 0) ((jLay jb nd.u).dims.getD 0 0)
              ((jLay jb nd.u).dims.getD 1 0) 0 nd.x))),
        pnormB W jb.q (jRedN jb nd.u) (jLay jb nd.u) eT
          (zPC (jLay jb nd.u).width (jLay jb nd.u).denseLen jb.lsb (nd.e - eT)
            ((jLay jb nd.u).stride.getD 0 0) ((jLay jb nd.u).dims.getD 0 0)
            ((jLay jb nd.u).dims.getD 1 0) 0 nd.x)⟩
    else none
  else none

/-- `jRenorm` on the balanced table. -/
def jRenormB (nd : JNode α) : Option (JNode α) :=
  if nd.A ≤ jb.aB then
    some ⟨nd.u, nd.A, nd.e, nd.x, nd.r, pnormB W jb.q (jRedL jb nd.u) (jLay jb nd.u) nd.e nd.x⟩
  else none

/-- `jCand` on the balanced table. -/
def jCandB (x : PC) : JNode α :=
  ⟨false, 2 ^ jb.lb, jb.P, x, ofInt 0, pnormB W jb.q jb.ln jb.Lb jb.P x⟩

def tfCoefOkB (ps : List (JNode α × JNode α)) (out : JNode α) : Bool :=
  ps.all (fun p => boxP jb p.1 && boxP jb p.2) &&
    match tfPairSum jb ps with
    | ⟨A, x, r⟩ =>
      match jRedWB n W jb A (2 * jb.P) x r jb.P with
      | some c => jExportOk c out
      | none => false

def tfAddOkB (a b out : JNode α) : Bool :=
  match (jAdd n jb a b).bind (jRenormB W jb) with
  | some c => jExportOk c out
  | none => false

def tfScaleZOkB (z : ℤ) (a out : JNode α) : Bool :=
  boxP jb a &&
    match jMul n W jb (jConstZ n jb z) a jb.P with
    | some m =>
      match jRedB n W jb m jb.P with
      | some o => jExportOk o out
      | none => false
    | none => false

def tfAffZOkB (z : ℤ) (neg : Bool) (a out : JNode α) : Bool :=
  match (jAdd n jb (jConstZ n jb z) (if neg then jNeg a else a)).bind (jRenormB W jb) with
  | some o => jExportOk o out
  | none => false

end Defs

/-! ### Equal to the `Block.lean` twins -/

section Eq

variable {α : Type} [CertArith α] {n : ℕ} {W : CertWeight} {jb : JBook}

theorem jRedWB_eq (A e : ℕ) (x : PC) (r : α) (eT : ℕ) :
    jRedWB n W jb A e x r eT = jRedW n W jb A e x r eT := by
  unfold jRedWB jRedW
  simp only [pnormB_eq]

theorem jRedB_eq (nd : JNode α) (eT : ℕ) : jRedB n W jb nd eT = jRed n W jb nd eT := by
  unfold jRedB jRed
  simp only [pnormB_eq]

theorem jRenormB_eq (nd : JNode α) : jRenormB W jb nd = jRenorm W jb nd := by
  unfold jRenormB jRenorm
  simp only [pnormB_eq]

theorem jCandB_eq (x : PC) : (jCandB W jb x : JNode α) = jCand W jb x := by
  unfold jCandB jCand
  simp only [pnormB_eq]

theorem tfCoefOkB_eq (ps : List (JNode α × JNode α)) (out : JNode α) :
    tfCoefOkB n W jb ps out = tfCoefOk n W jb ps out := by
  unfold tfCoefOkB tfCoefOk
  simp only [jRedWB_eq]
  rfl

theorem tfAddOkB_eq (a b out : JNode α) : tfAddOkB n W jb a b out = tfAddOk n W jb a b out := by
  unfold tfAddOkB tfAddOk
  simp only [jRenormB_eq]
  rfl

theorem tfAffZOkB_eq (z : ℤ) (neg : Bool) (a out : JNode α) :
    tfAffZOkB n W jb z neg a out = tfAffZOk n W jb z neg a out := by
  unfold tfAffZOkB tfAffZOk
  simp only [jRenormB_eq]
  rfl

theorem tfScaleZOkB_eq (z : ℤ) (a out : JNode α) :
    tfScaleZOkB n W jb z a out = tfScaleZOk n W jb z a out := by
  unfold tfScaleZOkB tfScaleZOk
  simp only [jRedB_eq]
  rfl

end Eq

end KAM.CertificateSharp.PackedTF

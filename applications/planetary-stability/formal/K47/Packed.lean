/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Init

/-!
# Arithmetic for polynomial witnesses

The digits are balanced in base 2b. Each intermediate result carries
a length and an upper bound on the magnitude of any coefficient.
Only at readout is the strict comparison with b required.
-/
@[expose] public section
namespace K47.Packed

def low (b : Nat) (x : Int) : Int := (x + b) % (2 * b) - b
def high (b : Nat) (x : Int) : Int := (x + b) / (2 * b)

def unpack (b : Nat) : Nat → Int → List Int
  | 0, _ => []
  | n+1, x => low b x :: unpack b n (high b x)

def mass (b : Nat) : Nat → Int → Nat
  | 0, _ => 0
  | n+1, x => (low b x).natAbs + mass b n (high b x)

structure Word where
  code : Int
  length : Nat
  bound : Nat

namespace Word

def constant (z : Int) : Word := ⟨z,1,z.natAbs⟩
def neg (x : Word) : Word := ⟨-x.code,x.length,x.bound⟩
def plus (x y : Word) : Word :=
  ⟨x.code+y.code,max x.length y.length,x.bound+y.bound⟩
def minus (x y : Word) : Word := x.plus y.neg
def times (x y : Word) : Word :=
  ⟨x.code*y.code,x.length+y.length,(x.length+y.length)*x.bound*y.bound⟩
def scale (x : Word) (k : Int) : Word := ⟨x.code*k,x.length,x.bound*k.natAbs⟩
def size (x : Word) (b : Nat) : Nat := mass b x.length x.code
def lower (x : Word) (b : Nat) : Int :=
  let v := low b x.code
  v + v.natAbs - x.size b

def prep (b : Nat) : List Int → Word
  | [] => ⟨0,0,0⟩
  | z :: l =>
    let x := prep b l
    ⟨z + x.code * (2*b), x.length+1, max z.natAbs x.bound⟩

def sum (f : Nat → Word) : Nat → Word
  | 0 => constant 0
  | n+1 => (sum f n).plus (f n)

end Word

def head : List Int → Int
  | [] => 0
  | z :: _ => z

def total : List Int → Int
  | [] => 0
  | z :: xs => z + total xs

def weights (inv : Nat) : Nat → List Int → List Int
  | _, [] => []
  | n, z :: xs => z * n * inv :: weights inv (n+1) xs

def deriv (inv : Nat) : List Int → List Int
  | [] => []
  | _ :: xs => weights inv 1 xs

end K47.Packed
end

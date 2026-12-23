/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Init

/-!
# Integer tests at a change of basis

A matrix consists of 24 packed rows of 24 signed, biased 128-bit words.
All entries have denominator 2^96. Products have denominator 2^192.
-/

@[expose] public section
namespace K47.Join
def unit : Nat := 2^96
def bias : Nat := 2^127
abbrev Rows := Nat → Nat
def elem (F : Rows) (i j : Nat) : Int :=
  ((F i / 2^(128*j) % 2^128 : Nat) : Int) - bias

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumTo f n + f n

def product (A B : Rows) (i j : Nat) :=
  sumTo (fun k ↦ elem A i k * elem B k j) 24

def size (K : Rows) (i : Nat) :=
  sumTo (fun j ↦ (elem K i j).natAbs) 24

def error (A B C : Rows) (i : Nat) :=
  sumTo (fun j ↦ (product A B i j - unit * elem C i j).natAbs) 24

structure Transfer where
  start : Rows
  last : Rows
  next : Rows
  change : Rows
  total : Rows

/-- Two proposed maps solve next * change = last and total * start = change
up to a row error of at most 10⁻²⁰ in each product. -/
def check (w : Transfer) (i : Nat) : Bool :=
  decide (100 * size w.change i ≤ 46637 * (unit : Int)) &&
  decide (size w.total i ≤ 492000000 * (unit : Int)) &&
  decide (10^20 * error w.next w.change w.last i ≤ (unit : Int)^2) &&
  decide (10^20 * error w.total w.start w.change i ≤ (unit : Int)^2)

def scan (w : Transfer) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => check w (i+n) && scan w i n

inductive Verified (w : Transfer) : Nat → Nat → Prop
  | rows {i n} (h : scan w i n = true) : Verified w i (i+n)
  | join {i j k} (a : Verified w i j) (b : Verified w j k) : Verified w i k

end K47.Join
end

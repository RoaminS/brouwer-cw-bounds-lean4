module
public import Mathlib
/- Copyright 2026 Romain Kocupyr.
Licensed under the Apache License, Version 2.0. -/
@[expose] public section

open Finset

abbrev BitVecCW (n : ℕ) := Fin n → Bool

def wt {n} (x : BitVecCW n) : ℕ := ∑ i, if x i then 1 else 0
def hd {n} (x y : BitVecCW n) : ℕ := ∑ i, if x i = y i then 0 else 1

def IsConstantWeightCode (n d w M : ℕ) : Prop :=
  ∃ C : Finset (Fin n → Bool), C.card = M ∧ (∀ x ∈ C, wt x = w) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hd x y

def Upper (n d w B : ℕ) : Prop := ∀ M, IsConstantWeightCode n d w M → M ≤ B

abbrev Cells := Bool × Bool → ℕ
def cells {n} (s : Finset (Fin n)) (x y : BitVecCW n) : Cells :=
  fun p => (s.filter fun i => (x i, y i) = p).card

def layer (n w t : ℕ) : Cells
  | (true, true) => t
  | (false, false) => n + t - 2*w
  | _ => w - t

def dropCell (z : Cells) (p : Bool × Bool) : Cells :=
  fun q => z q - if p = q then 1 else 0

def peel (p : Bool × Bool) (f : Cells → ℤ) (z : Cells) : ℤ :=
  if z p = 0 then 0 else (z p : ℤ) * f (dropCell z p)

def Hahn : ℕ → Cells → ℤ
  | 0, _ => 1
  | j+1, z => peel (true,true) (peel (false,false) (Hahn j)) z -
      peel (true,false) (peel (false,true) (Hahn j)) z

def alt {n} (x : BitVecCW n) (i k : Fin n) : ℤ :=
  (if x i then 1 else 0) - (if x k then 1 else 0)

def energy {n} (j : ℕ) (s : Finset (Fin n)) (C : Finset (BitVecCW n))
    (v : BitVecCW n → ℤ) : ℤ :=
  ∑ x ∈ C, ∑ y ∈ C, v x * v y * Hahn j (cells s x y)

theorem johnson {n d w B : ℕ} (h : Upper n d w B) :
    Upper (n+1) d (w+1) ((n+1)*B/(w+1)) := by sorry

theorem mono_length {n m d w M : ℕ} (h : n ≤ m) (c : IsConstantWeightCode n d w M) :
    IsConstantWeightCode m d w M := by sorry

theorem mono_distance {n d e w M : ℕ} (h : e ≤ d) (c : IsConstantWeightCode n d w M) :
    IsConstantWeightCode n e w M := by sorry

theorem complement_cw {n d w M : ℕ} (c : IsConstantWeightCode n d w M) :
    IsConstantWeightCode n d (n-w) M := by sorry

theorem delsarte_identity {n} (j : ℕ) (s : Finset (Fin n)) (C : Finset (BitVecCW n))
    (v : BitVecCW n → ℤ) :
    2 * energy (j+1) s C v =
      ∑ i ∈ s, ∑ k ∈ s.erase i,
        energy j ((s.erase i).erase k) C (fun x => v x * alt x i k) := by sorry

theorem delsarte {n} (j : ℕ) (s : Finset (Fin n)) (C : Finset (BitVecCW n))
    (v : BitVecCW n → ℤ) : 0 ≤ energy j s C v := by sorry

theorem cw_20_6_9 : Upper 20 6 9 1361 := by sorry

theorem cw_20_6_10 : Upper 20 6 10 1419 := by sorry

theorem cw_21_6_9 : Upper 21 6 9 2314 := by sorry

theorem cw_22_6_9 : Upper 22 6 9 3733 := by sorry

theorem cw_24_6_11 : Upper 24 6 11 14670 := by sorry

theorem cw_24_6_12 : Upper 24 6 12 15898 := by sorry

theorem cw_25_6_11 : Upper 25 6 11 24591 := by sorry

theorem cw_25_6_12 : Upper 25 6 12 30560 := by sorry

theorem cw_26_6_11 : Upper 26 6 11 41483 := by sorry

theorem cw_26_6_13 : Upper 26 6 13 61121 := by sorry

theorem cw_27_6_11 : Upper 27 6 11 65756 := by sorry

theorem cw_28_6_11 : Upper 28 6 11 103232 := by sorry

theorem cw_23_10_10 : Upper 23 10 10 115 := by sorry

theorem cw_23_10_11 : Upper 23 10 11 134 := by sorry

theorem cw_24_10_10 : Upper 24 10 10 169 := by sorry

theorem cw_25_10_9 : Upper 25 10 9 155 := by sorry

theorem cw_25_10_10 : Upper 25 10 10 261 := by sorry

theorem cw_28_10_13 : Upper 28 10 13 2436 := by sorry

theorem cw_28_10_14 : Upper 28 10 14 2627 := by sorry

theorem cw_28_12_14 : Upper 28 12 14 263 := by sorry

theorem cw_29_12_11 : Upper 29 12 11 196 := by sorry

theorem cw_29_12_12 : Upper 29 12 12 297 := by sorry

theorem cw_30_12_10 : Upper 30 12 10 155 := by sorry

theorem cw_30_12_11 : Upper 30 12 11 267 := by sorry

theorem cw_31_12_10 : Upper 31 12 10 194 := by sorry

theorem cw_31_12_11 : Upper 31 12 11 379 := by sorry

theorem cw_32_12_10 : Upper 32 12 10 244 := by sorry

theorem cw_32_12_11 : Upper 32 12 11 567 := by sorry

theorem cw_32_12_15 : Upper 32 12 15 2509 := by sorry

theorem cw_32_12_16 : Upper 32 12 16 2650 := by sorry

theorem cw_31_14_14 : Upper 31 14 14 166 := by sorry

theorem cw_31_14_15 : Upper 31 14 15 182 := by sorry

theorem cw_32_14_13 : Upper 32 14 13 182 := by sorry

theorem cw_32_14_14 : Upper 32 14 14 232 := by sorry

theorem cw_32_14_15 : Upper 32 14 15 276 := by sorry

theorem cw_32_14_16 : Upper 32 14 16 294 := by sorry

theorem cw_26_6_13_J : Upper 26 6 13 61120 := by sorry

theorem cw_30_12_12_J : Upper 30 12 12 490 := by sorry

theorem cw_32_12_11_J : Upper 32 12 11 564 := by sorry

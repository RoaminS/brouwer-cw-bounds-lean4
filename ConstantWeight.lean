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

set_option maxHeartbeats 2000000

theorem johnson {n d w B : ℕ} (h : Upper n d w B) :
    Upper (n+1) d (w+1) ((n+1)*B/(w+1)) := by
  rintro M ⟨C,hC,hw,hdist⟩
  have slice (i : Fin (n+1)) : (C.filter (fun x => x i = true)).card ≤ B := by
    let S := C.filter (fun x => x i = true)
    let e := Equiv.swap (0 : Fin (n+1)) i
    let f : BitVecCW (n+1) → BitVecCW n := fun x j => x (e j.succ)
    have hi (x) (hx : x ∈ S) : x (e 0) = true := by
      simpa [e] using (mem_filter.mp hx).2
    have dist (x) (hx : x ∈ S) (y) (hy : y ∈ S) : hd x y = hd (f x) (f y) := by
      unfold hd
      rw [← Equiv.sum_comp e (fun j => if x j = y j then (0 : ℕ) else 1), Fin.sum_univ_succ]
      simp only [hi x hx, hi y hy, ↓reduceIte, zero_add]
      rfl
    apply h
    refine ⟨S.image f, card_image_of_injOn ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      refine Fin.cases ?_ (fun l => ?_) k
      · rw [hi x hx, hi y hy]
      · exact congrFun hxy l
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      have hh := hw x (mem_filter.mp hx).1
      unfold wt at hh ⊢
      rw [← Equiv.sum_comp e (fun j => if x j then (1 : ℕ) else 0), Fin.sum_univ_succ] at hh
      simp only [hi x hx, ↓reduceIte] at hh
      change 1 + wt (f x) = w+1 at hh
      change wt (f x) = w
      omega
    · intro u hu v hv huv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      rw [← dist x hx y hy]
      exact hdist x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (fun h => huv (congrArg f h))
  apply (Nat.le_div_iff_mul_le (by omega : 0 < w+1)).mpr
  calc
    M * (w+1) = ∑ x ∈ C, wt x := by rw [sum_congr rfl hw]; simp [hC]
    _ = ∑ i : Fin (n+1), (C.filter (fun x => x i = true)).card := by
      unfold wt
      rw [sum_comm]
      simp
    _ ≤ ∑ _i : Fin (n+1), B := sum_le_sum fun i _ => slice i
    _ = _ := by simp

theorem mono_length {n m d w M : ℕ} (h : n ≤ m) (c : IsConstantWeightCode n d w M) :
    IsConstantWeightCode m d w M := by
  induction m, h using Nat.le_induction with
  | base => exact c
  | succ m _ ih =>
    obtain ⟨C,hC,hw,hh⟩ := ih
    let f : BitVecCW m → BitVecCW (m+1) := fun x => Fin.cons false x
    have inj : Function.Injective f := by
      intro x y he
      funext i
      simpa [f] using congrFun he i.succ
    refine ⟨C.image f, (card_image_of_injective C inj).trans hC, ?_, ?_⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      unfold wt
      rw [Fin.sum_univ_succ]
      simpa [f,wt] using hw x hx
    · intro u hu v hv hne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      simpa [f,hd,Fin.sum_univ_succ] using hh x hx y hy (fun h => hne (congrArg f h))

theorem mono_distance {n d e w M : ℕ} (h : e ≤ d) (c : IsConstantWeightCode n d w M) :
    IsConstantWeightCode n e w M := by
  obtain ⟨C,hC,hw,hh⟩ := c
  exact ⟨C,hC,hw,fun x hx y hy hne => h.trans (hh x hx y hy hne)⟩

theorem complement_cw {n d w M : ℕ} (c : IsConstantWeightCode n d w M) :
    IsConstantWeightCode n d (n-w) M := by
  obtain ⟨C,hC,hw,hh⟩ := c
  let f : BitVecCW n → BitVecCW n := fun x i => !(x i)
  have inj : Function.Injective f := by
    intro x y he
    simpa [f,funext_iff] using he
  refine ⟨C.image f, (card_image_of_injective C inj).trans hC, ?_, ?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have ht : wt (f x) + wt x = n := by
      unfold wt
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : Fin n, 1 := by
          apply sum_congr rfl
          intro i _
          by_cases h : x i = true <;> simp [f,h]
        _ = n := by simp
    rw [hw x hx] at ht
    omega
  · intro u hu v hv hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    simpa [hd,f] using hh x hx y hy (fun h => hne (congrArg f h))

variable {n : ℕ}

theorem cell_erase (s : Finset (Fin n)) (x y : BitVecCW n) (i : Fin n) (hi : i ∈ s) :
    cells (s.erase i) x y = dropCell (cells s x y) (x i,y i) := by
  funext p
  have he : (s.erase i).filter (fun j => (x j,y j) = p) =
      (s.filter (fun j => (x j,y j) = p)).erase i := by
    ext j
    simp [and_assoc]
  simp only [dropCell,cells,he]
  split
  · next h => exact card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)
  · next h => simp [erase_eq_of_notMem (show i ∉ s.filter (fun j => (x j,y j) = p) by simp [h])]

theorem peel_sum (s : Finset (Fin n)) (x y : BitVecCW n)
    (p : Bool × Bool) (f : Cells → ℤ) :
    peel p f (cells s x y) =
      ∑ i ∈ s, if (x i,y i) = p then f (cells (s.erase i) x y) else 0 := by
  rw [← sum_filter]
  calc
    _ = ∑ _i ∈ s.filter (fun j => (x j,y j) = p), f (dropCell (cells s x y) p) := by
      simp only [sum_const,nsmul_eq_mul,peel]
      change _ = (cells s x y p : ℤ) * _
      split <;> simp_all
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨his,hp⟩ := mem_filter.mp hi
      rw [cell_erase s x y i his, hp]

theorem two_peel (s : Finset (Fin n)) (x y : BitVecCW n)
    (p q : Bool × Bool) (f : Cells → ℤ) :
    peel p (peel q f) (cells s x y) =
      ∑ i ∈ s, ∑ k ∈ s.erase i,
        if (x i,y i) = p ∧ (x k,y k) = q then f (cells ((s.erase i).erase k) x y) else 0 := by
  rw [peel_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (x i,y i) = p <;> simp [h,peel_sum]

theorem peel_swap (p q : Bool × Bool) (hp : p ≠ q) (f : Cells → ℤ) (z : Cells) :
    peel p (peel q f) z = peel q (peel p f) z := by
  have he : dropCell (dropCell z p) q = dropCell (dropCell z q) p := by
    funext a
    simp only [dropCell]
    omega
  have h1 : dropCell z p q = z q := by simp [dropCell,hp]
  have h2 : dropCell z q p = z p := by simp [dropCell,Ne.symm hp]
  simp only [peel,h1,h2,he]
  split_ifs <;> ring

theorem expandH (j : ℕ) (s : Finset (Fin n)) (x y : BitVecCW n) :
    2 * Hahn (j+1) (cells s x y) =
      ∑ i ∈ s, ∑ k ∈ s.erase i, alt x i k * alt y i k *
        Hahn j (cells ((s.erase i).erase k) x y) := by
  let f := Hahn j
  let z := cells s x y
  calc
    _ = (peel (true,true) (peel (false,false) f) z +
        peel (false,false) (peel (true,true) f) z) -
        (peel (true,false) (peel (false,true) f) z +
        peel (false,true) (peel (true,false) f) z) := by
      rw [peel_swap (false,false) (true,true) (by decide),
          peel_swap (false,true) (true,false) (by decide)]
      change 2 * (peel (true,true) (peel (false,false) f) z -
        peel (true,false) (peel (false,true) f) z) = _
      ring
    _ = _ := by
      dsimp only [z,f]
      simp only [two_peel,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      unfold alt
      cases x i <;> cases y i <;> cases x k <;> cases y k <;> simp

theorem delsarte_identity {n} (j : ℕ) (s : Finset (Fin n)) (C : Finset (BitVecCW n))
    (v : BitVecCW n → ℤ) :
    2 * energy (j+1) s C v =
      ∑ i ∈ s, ∑ k ∈ s.erase i,
        energy j ((s.erase i).erase k) C (fun x => v x * alt x i k) := by
  unfold energy
  simp only [mul_sum]
  have swap4 (g : BitVecCW n → BitVecCW n → Fin n → Fin n → ℤ) :
      (∑ x ∈ C, ∑ y ∈ C, ∑ i ∈ s, ∑ k ∈ s.erase i, g x y i k) =
        ∑ i ∈ s, ∑ k ∈ s.erase i, ∑ x ∈ C, ∑ y ∈ C, g x y i k := by
    simp_rw [show ∀ x, (∑ y ∈ C, ∑ i ∈ s, ∑ k ∈ s.erase i, g x y i k) =
      ∑ i ∈ s, ∑ y ∈ C, ∑ k ∈ s.erase i, g x y i k from fun x => sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [show ∀ x, (∑ y ∈ C, ∑ k ∈ s.erase i, g x y i k) =
      ∑ k ∈ s.erase i, ∑ y ∈ C, g x y i k from fun x => sum_comm]
    exact sum_comm
  rw [← swap4 (fun x y i k => v x * alt x i k * (v y * alt y i k) *
    Hahn j (cells ((s.erase i).erase k) x y))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_left_comm,expandH,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem delsarte {n} (j : ℕ) (s : Finset (Fin n)) (C : Finset (BitVecCW n))
    (v : BitVecCW n → ℤ) : 0 ≤ energy j s C v := by
  induction j generalizing s v with
  | zero =>
    simp only [energy,Hahn,mul_one,← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  | succ j ih =>
    have h := delsarte_identity j s C v
    have hx : 0 ≤ 2 * energy (j+1) s C v := by
      rw [h]
      exact sum_nonneg fun i _ => sum_nonneg fun k _ => ih _ _
    omega

def walk : Finset (Fin n) → ℕ → (List (Fin n) → ℤ) → ℤ
  | _, 0, f => f []
  | s, k+1, f => ∑ i ∈ s, walk (s.erase i) k (fun l => f (i::l))

theorem walk_nonneg (s : Finset (Fin n)) (k : ℕ) (f : List (Fin n) → ℤ)
    (h : ∀ l, 0 ≤ f l) : 0 ≤ walk s k f := by
  induction k generalizing s f with
  | zero => exact h []
  | succ k ih => exact sum_nonneg fun i _ => ih _ _ (fun l => h (i::l))

theorem walk_add (s : Finset (Fin n)) (k : ℕ) (f g : List (Fin n) → ℤ) :
    walk s k (fun l => f l + g l) = walk s k f + walk s k g := by
  induction k generalizing s f g with
  | zero => rfl
  | succ k ih => simp only [walk,ih,sum_add_distrib]

theorem walk_sub (s : Finset (Fin n)) (k : ℕ) (f g : List (Fin n) → ℤ) :
    walk s k (fun l => f l - g l) = walk s k f - walk s k g := by
  induction k generalizing s f g with
  | zero => rfl
  | succ k ih => simp only [walk,ih,sum_sub_distrib]

theorem walk_mul (s : Finset (Fin n)) (k : ℕ) (a : ℤ) (f : List (Fin n) → ℤ) :
    walk s k (fun l => a * f l) = a * walk s k f := by
  induction k generalizing s f with
  | zero => rfl
  | succ k ih => simp only [walk,ih,mul_sum]

theorem walk_sum (s : Finset (Fin n)) (k : ℕ) (C : Finset (BitVecCW n))
    (f : BitVecCW n → List (Fin n) → ℤ) :
    walk s k (fun l => ∑ x ∈ C, f x l) = ∑ x ∈ C, walk s k (f x) := by
  induction k generalizing s f with
  | zero => rfl
  | succ k ih =>
    simp only [walk]
    conv => rhs; rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact ih (s.erase i) (fun x l => f x (i::l))

def fall : ℕ → ℕ → ℤ
  | _, 0 => 1
  | m, k+1 => (m : ℤ) * fall (m-1) k

theorem walk_const (s : Finset (Fin n)) (k : ℕ) (a : ℤ) :
    walk s k (fun _ => a) = fall s.card k * a := by
  induction k generalizing s with
  | zero => simp [walk,fall]
  | succ k ih =>
    rw [walk,fall]
    calc
      _ = ∑ _i ∈ s, fall (s.card-1) k * a := by
        apply sum_congr rfl
        intro i hi
        rw [ih,card_erase_of_mem hi]
      _ = _ := by simp [mul_assoc]

def hit (x : BitVecCW n) (P : List Bool) (l : List (Fin n)) : ℤ :=
  if l.map x = P then 1 else 0

def agree : List Bool → List Bool → Cells → ℤ
  | [], [], _ => 1
  | a::P, b::Q, z => peel (a,b) (agree P Q) z
  | _, _, _ => 0

theorem walk_hit (s : Finset (Fin n)) (x y : BitVecCW n)
    (P Q : List Bool) (he : P.length = Q.length) :
    walk s P.length (fun l => hit x P l * hit y Q l) = agree P Q (cells s x y) := by
  induction P generalizing Q s with
  | nil =>
    cases Q with
    | nil => simp [walk,hit,agree]
    | cons => simp at he
  | cons a P ih =>
    cases Q with
    | nil => simp at he
    | cons b Q =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [List.length_cons, walk, agree, peel_sum]
      apply sum_congr rfl
      intro i _
      by_cases hx : x i = a
      · by_cases hy : y i = b
        · simpa [hit,hx,hy] using ih (s.erase i) Q he
        · simp [hit,hy,walk_const]
      · simp [hit,hx,walk_const]

theorem walk_single (s : Finset (Fin n)) (x : BitVecCW n) (P : List Bool) :
    walk s P.length (hit x P) = agree P P (cells s x x) := by
  rw [← walk_hit s x x P P rfl]
  congr 1
  funext l
  simp [hit]

structure Cut where
  a : ℕ
  b : ℕ
  h : ℕ
  p : ℤ
  r : ℤ
  q : ℤ

def Cut.pattern (c : Cut) (v : Bool) :=
  List.replicate c.a true ++ List.replicate c.b false ++ List.replicate c.h v

def probe (c : Cut) (x : BitVecCW n) (l : List (Fin n)) : ℤ :=
  c.p * hit x (c.pattern true) l + c.r * hit x (c.pattern false) l

def linear (c : Cut) (z : Cells) : ℤ :=
  c.p * agree (c.pattern true) (c.pattern true) z +
  c.r * agree (c.pattern false) (c.pattern false) z

def gram (c : Cut) (z : Cells) : ℤ :=
  c.p*c.p * agree (c.pattern true) (c.pattern true) z +
  c.p*c.r * agree (c.pattern true) (c.pattern false) z +
  c.r*c.p * agree (c.pattern false) (c.pattern true) z +
  c.r*c.r * agree (c.pattern false) (c.pattern false) z

theorem walk_probe (s : Finset (Fin n)) (c : Cut) (x : BitVecCW n) :
    walk s (c.a+c.b+c.h) (probe c x) = linear c (cells s x x) := by
  have hh (v : Bool) : walk s (c.a+c.b+c.h) (hit x (c.pattern v)) =
      agree (c.pattern v) (c.pattern v) (cells s x x) := by
    simpa only [Cut.pattern,List.length_append,List.length_replicate] using walk_single s x (c.pattern v)
  unfold linear
  change walk s _ (fun l => c.p * hit x (c.pattern true) l +
    c.r * hit x (c.pattern false) l) = _
  rw [walk_add,walk_mul,walk_mul,hh,hh]

theorem walk_gram (s : Finset (Fin n)) (c : Cut) (x y : BitVecCW n) :
    walk s (c.a+c.b+c.h) (fun l => probe c x l * probe c y l) = gram c (cells s x y) := by
  have hh (u v : Bool) : walk s (c.a+c.b+c.h)
      (fun l => hit x (c.pattern u) l * hit y (c.pattern v) l) =
      agree (c.pattern u) (c.pattern v) (cells s x y) := by
    simpa only [Cut.pattern,List.length_append,List.length_replicate] using
      walk_hit s x y (c.pattern u) (c.pattern v) (by simp [Cut.pattern])
  unfold gram
  simp only [← hh,← walk_mul,← walk_add]
  congr 1
  funext l
  unfold probe
  ring

theorem layer_eq {w : ℕ} (x y : BitVecCW n) (hx : wt x = w) (hy : wt y = w) :
    let t := cells univ x y (true,true)
    cells univ x y = layer n w t ∧ hd x y + 2*t = 2*w ∧ t ≤ w := by
  let z := cells univ x y
  have ha : z (true,true) + z (true,false) = w := by
    rw [← hx]
    simp only [z,cells,wt,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> decide
  have hb : z (true,true) + z (false,true) = w := by
    rw [← hy]
    simp only [z,cells,wt,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> decide
  have hc : z (false,false) + z (true,true) + hd x y = n := by
    calc
      _ = ∑ _i : Fin n, 1 := by
        simp only [z,cells,hd,card_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        cases x i <;> cases y i <;> decide
      _ = _ := by simp
  have hd' : z (false,true) + z (true,false) = hd x y := by
    simp only [z,cells,hd,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> cases y i <;> decide
  change z = layer n w (z (true,true)) ∧ hd x y + 2*z (true,true) = 2*w ∧ z (true,true) ≤ w
  refine ⟨?_,by omega,by omega⟩
  funext ⟨a,b⟩
  cases a <;> cases b <;> simp only [layer] <;> omega

theorem self_layer {w : ℕ} (x : BitVecCW n) (hx : wt x = w) :
    cells univ x x = layer n w w := by
  obtain ⟨h,h',_⟩ := layer_eq x x hx hx
  have : hd x x = 0 := by simp [hd]
  rwa [show cells univ x x (true,true) = w by omega] at h

def raw (n w M : ℕ) (c : Cut) (z : Cells) : ℤ :=
  (M : ℤ)*M * gram c z - (2*c.q+1)*M * linear c (layer n w w) +
    c.q*(c.q+1)*fall n (c.a+c.b+c.h)

theorem raw_nonneg {w M : ℕ} (C : Finset (BitVecCW n))
    (hC : C.card = M) (hw : ∀ x ∈ C, wt x = w) (c : Cut) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, raw n w M c (cells univ x y) := by
  let k := c.a+c.b+c.h
  let F := fun l => ∑ x ∈ C, probe c x l
  have h : 0 ≤ walk univ k (fun l => F l * F l - (2*c.q+1)*F l + c.q*(c.q+1)) := by
    apply walk_nonneg
    intro l
    by_cases h : F l ≤ c.q
    · nlinarith only [mul_nonneg (show 0 ≤ c.q-F l by omega) (show 0 ≤ c.q+1-F l by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ F l-c.q by omega) (show 0 ≤ F l-(c.q+1) by omega)]
  have he : walk univ k F = (M : ℤ) * linear c (layer n w w) := by
    unfold F
    rw [walk_sum _ _ C (probe c)]
    calc
      _ = ∑ _x ∈ C, linear c (layer n w w) := by
        apply sum_congr rfl
        intro x hx
        exact (walk_probe univ c x).trans (congrArg (linear c) (self_layer x (hw x hx)))
      _ = _ := by simp [hC]
  have hg : walk univ k (fun l => F l * F l) =
      ∑ x ∈ C, ∑ y ∈ C, gram c (cells univ x y) := by
    unfold F
    simp only [sum_mul]
    simp only [mul_sum]
    rw [walk_sum _ _ C (fun x l => ∑ y ∈ C, probe c x l * probe c y l)]
    apply sum_congr rfl
    intro x _
    rw [walk_sum _ _ C (fun y l => probe c x l * probe c y l)]
    exact sum_congr rfl fun y _ => walk_gram univ c x y
  rw [walk_add,walk_sub,hg,walk_mul,he,walk_const,card_univ,Fintype.card_fin] at h
  have h' := mul_nonneg (mul_self_nonneg (M : ℤ)) h
  simp only [raw,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hC,← mul_sum]
  dsimp only [k] at h'
  linarith only [h']

inductive Basis where
  | K (j : ℕ)
  | R (c : Cut)

def val (n w M : ℕ) (z : Cells) : Basis → ℤ
  | .K j => Hahn j z
  | .R c => raw n w M c z

abbrev Dual := List (ℕ × Basis)
def score (n w M : ℕ) (z : Cells) : Dual → ℤ
  | [] => 0
  | (a,b)::L => (a : ℤ)*val n w M z b + score n w M z L

theorem score_nonneg {w M : ℕ} (C : Finset (BitVecCW n))
    (hC : C.card = M) (hw : ∀ x ∈ C, wt x = w) (L : Dual) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, score n w M (cells univ x y) L := by
  induction L with
  | nil => simp [score]
  | cons ab L ih =>
    obtain ⟨a,b⟩ := ab
    simp only [score,sum_add_distrib,← mul_sum]
    refine add_nonneg (mul_nonneg (by positivity) ?_) ih
    cases b with
    | K j => simpa [energy,_root_.val] using delsarte j univ C (fun _ => 1)
    | R c => exact raw_nonneg C hC hw c

def checkCW (n d w B : ℕ) (L : Dual) (cap : ℤ) : Bool :=
  decide (score n w (B+1) (layer n w w) L + B * cap < 0) &&
  (List.range (w+1)).all (fun t => decide (d + 2*t ≤ 2*w →
    score n w (B+1) (layer n w t) L ≤ cap))

theorem certify {n d w B : ℕ} (L : Dual) (cap : ℤ)
    (ok : checkCW n d w B L cap = true) : Upper n d w B := by
  simp only [checkCW,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  rintro M ⟨S,hS,hw,hh⟩
  by_contra! h
  obtain ⟨C,hsub,hC⟩ := Finset.exists_subset_card_eq (show B+1 ≤ S.card by omega)
  have hc : ∀ x ∈ C, wt x = w := fun x hx => hw x (hsub hx)
  have hn := score_nonneg C hC hc L
  have hn' : (∑ x ∈ C, ∑ y ∈ C, score n w (B+1) (cells univ x y) L) < 0 := by
    apply Finset.sum_neg
    · intro x hx
      rw [← add_sum_erase _ _ hx,self_layer x (hc x hx)]
      refine lt_of_le_of_lt (add_le_add le_rfl ?_) ok.1
      calc
        _ ≤ ∑ _y ∈ C.erase x, cap := by
          apply sum_le_sum
          intro y hy
          obtain ⟨hne,hy'⟩ := mem_erase.mp hy
          obtain ⟨he,hdis,ht⟩ := layer_eq x y (hc x hx) (hc y hy')
          have hh' := hh x (hsub hx) y (hsub hy') (Ne.symm hne)
          rw [he]
          exact ok.2 _ (by omega) (by omega)
        _ = _ := by simp [card_erase_of_mem hx,hC]
    · exact card_pos.mp (by omega)
  exact (not_lt_of_ge hn) hn'


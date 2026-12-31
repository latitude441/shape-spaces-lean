/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FactSep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the large hosts of Section 4.1, the columns, the rows and the caps. Written from the Lean proof.

The columns are the integers 0, .., N + 100 and f >= 1 further numbers that are not integers, each between p and p + 1 with p congruent to 3 or 7 modulo 12 and p < L. The number L does not depend on N. The finite set of these numbers has N + 101 + f members; xs lists it in increasing order, so the list is strictly monotone (card, mono, rng).
The code of a column u is the sum of its floor and its ceiling. It is 2u for an integer and odd for the other columns. So comparisons of u with integers and half integers are comparisons of the code (cod_of). A column and the next one have no integer between them, and this gives the rules for the codes of neighbours (ok).
fr_sign. A frame cap at the cell of a column and a row has a sign that depends on the row, the number of the column and its code only; this is read off from the formulas of the caps.

=== STATEMENTS
* ok : For N >= L + 10 the codes of the columns satisfy these rules: each code is even, or it is odd with a place congruent to 3 or 7 modulo 12 and less than 2N - 12; the codes do not decrease; and there is no integer strictly between a column and the next one.
* fr_sign : If a frame cap is <= 0 at the cell of a column and a row, then the cell is in the explicit list of places for this cap; if it is negative there, the cell is in the explicit smaller list.
* rng : The columns of the host for N are exactly the integers 0, .., N + 100 and the f numbers that are not integers.
* mono : The list of the columns is strictly increasing.
-/

/-! # Nameless spaces: fact a

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open scoped Classical

/-! ### 1. The data that do not depend on `N_*` -/
/-- the `f ≥ 1` columns that are not integers. Each one has the place `p` (the integer below it) with `p ≡ 3` or `7` modulo 12 ([MF, Section A.3], "Columns and rows"); `L` is a bound for all that does not depend on `N_*` -/
structure Cols where
  f : ℕ
  f1 : 1 ≤ f
  w : Fin f → ℝ
  wi : Function.Injective w
  L : ℕ
  wp : ∀ i, ∃ p : ℕ, (p : ℝ) < w i ∧ w i < p + 1 ∧ p < L ∧ (p % 12 = 3 ∨ p % 12 = 7)

namespace Cols

variable (S : Cols)

/-- `u` is a column for some `N_*` -/
def IsCol (u : ℝ) : Prop := (∃ k : ℕ, u = k) ∨ ∃ i, u = S.w i

noncomputable def ints (N : ℕ) : Finset ℝ := (Finset.range (N + 101)).image fun k : ℕ => (k : ℝ)

noncomputable def nons : Finset ℝ := Finset.univ.image S.w

theorem w_ne (i : Fin S.f) (k : ℕ) : S.w i ≠ k := fun h => by
  obtain ⟨p, h1, h2, -⟩ := S.wp i
  rw [h] at h1 h2
  have : p < k := by exact_mod_cast h1
  have : k < p + 1 := by exact_mod_cast h2
  omega

theorem card (N : ℕ) : (ints N ∪ S.nons).card = N + 101 + S.f := by
  rw [Finset.card_union_of_disjoint, ints, nons, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Finset.card_image_of_injective _ S.wi, Finset.card_univ, Fintype.card_fin]
  refine Finset.disjoint_left.2 fun u h1 h2 => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨i, -, h⟩ := Finset.mem_image.1 h2
  exact S.w_ne i k h

/-- the columns for `N_* = N` in their order: the integers `0, ..., N + 100` and the numbers `w i` -/
noncomputable def xs (N : ℕ) : Fin (N + 101 + S.f) → ℝ := (ints N ∪ S.nons).orderEmbOfFin (S.card N)

theorem mono (N : ℕ) : StrictMono (S.xs N) := ((ints N ∪ S.nons).orderEmbOfFin (S.card N)).strictMono

theorem rng (N : ℕ) (u : ℝ) : (∃ t, S.xs N t = u) ↔ (∃ k : ℕ, k ≤ N + 100 ∧ u = k) ∨ ∃ i, u = S.w i := by
  have : (∃ t, S.xs N t = u) ↔ u ∈ Set.range ((ints N ∪ S.nons).orderEmbOfFin (S.card N)) := Iff.rfl
  rw [this, Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_union, ints, nons, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨i, -, rfl⟩)
    · exact Or.inl ⟨k, by have := Finset.mem_range.1 hk; omega, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨k, Finset.mem_range.2 (by omega), rfl⟩
    · exact Or.inr ⟨i, Finset.mem_univ _, rfl⟩

theorem isCol (N : ℕ) (t) : S.IsCol (S.xs N t) := by
  rcases (S.rng N _).1 ⟨t, rfl⟩ with ⟨k, -, h⟩ | h
  · exact Or.inl ⟨k, h⟩
  · exact Or.inr h

/-- the columns as a function on `ℕ`, and their codes -/
noncomputable def xe (N : ℕ) (t : ℕ) : ℝ := if h : t < N + 101 + S.f then S.xs N ⟨t, h⟩ else 0

noncomputable def C (N : ℕ) (t : ℕ) : ℤ := ⌊S.xe N t⌋ + ⌈S.xe N t⌉

theorem xe_val (N : ℕ) (t : Fin (N + 101 + S.f)) : S.xe N t.val = S.xs N t := by unfold xe; rw [dif_pos t.2]

theorem cod_of (x : ℝ) : Cod x (⌊x⌋ + ⌈x⌉) := by
  by_cases h : ∃ k : ℤ, x = k
  · obtain ⟨k, rfl⟩ := h; left; exact ⟨k, rfl, by rw [Int.floor_intCast, Int.ceil_intCast]; ring⟩
  · right
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne h1 fun q => h ⟨_, q.symm⟩
    refine ⟨⌊x⌋, h3, h2, ?_⟩
    have : ⌈x⌉ = ⌊x⌋ + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]; ring

theorem cod (N t : ℕ) : Cod (S.xe N t) (S.C N t) := cod_of _

theorem ok (N : ℕ) (hN : S.L + 10 ≤ N) : CodeOK N S.f (S.C N) := by
  have val : ∀ t, t < N + 101 + S.f → 0 ≤ S.C N t ∧ (S.C N t % 2 = 0 ∨ (S.C N t % 2 = 1 ∧ (S.C N t / 2 % 12 = 3 ∨ S.C N t / 2 % 12 = 7) ∧ S.C N t < 2 * N - 12)) := fun t ht => by
    have hc := S.cod N t
    have e : S.xe N t = S.xs N ⟨t, ht⟩ := S.xe_val N ⟨t, ht⟩
    rcases (S.rng N _).1 ⟨⟨t, ht⟩, rfl⟩ with ⟨k, hk, h⟩ | ⟨i, h⟩
    · have a := (hc.le k).1 (by rw [e, h]; push_cast; exact le_rfl)
      have b := (hc.ge k).1 (by rw [e, h]; push_cast; exact le_rfl)
      omega
    · obtain ⟨p, p1, p2, p3, p4⟩ := S.wp i
      have a := (hc.lt p).1 (by rw [e, h]; push_cast; exact p1)
      have b := (hc.gt (p + 1)).1 (by rw [e, h]; push_cast; exact p2)
      omega
  refine ⟨val, fun t ht => ?_⟩
  have h1 := val t (by omega)
  have h2 := val (t + 1) ht
  have lt : S.xe N t < S.xe N (t + 1) := by
    have e1 := S.xe_val N ⟨t, by omega⟩
    have e2 := S.xe_val N ⟨t + 1, ht⟩
    rw [e1, e2]; exact S.mono N (Fin.lt_def.2 (Nat.lt_succ_self t))
  have c1 := S.cod N t
  have c2 := S.cod N (t + 1)
  -- the next integer
  set p := S.C N t / 2 with hp
  have a1 := (c1.gt (p + 1)).2 (by omega)
  have ex : ∃ s, S.xs N s = ((p + 1 : ℤ) : ℝ) ∨ N + 100 < p + 1 := by
    by_cases q : p + 1 ≤ N + 100
    · obtain ⟨s, hs⟩ := (S.rng N ((p + 1).toNat : ℝ)).2 (Or.inl ⟨(p + 1).toNat, by omega, rfl⟩)
      refine ⟨s, Or.inl ?_⟩
      rw [hs]; have : (((p + 1).toNat : ℤ) : ℝ) = ((p + 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      exact_mod_cast this
    · exact ⟨⟨0, by omega⟩, Or.inr (by omega)⟩
  have b1 : S.xe N (t + 1) ≤ ((p + 1 : ℤ) : ℝ) := by
    obtain ⟨s, hs | hs⟩ := ex
    · rw [← hs]
      have e1 := S.xe_val N ⟨t, by omega⟩
      have e2 := S.xe_val N ⟨t + 1, ht⟩
      rw [e2]
      refine (S.mono N).monotone (Fin.le_def.2 ?_)
      have : (⟨t, by omega⟩ : Fin (N + 101 + S.f)) < s := (S.mono N).lt_iff_lt.1 (by rw [← e1, hs]; exact a1)
      have := Fin.lt_def.1 this
      show t + 1 ≤ s.val; exact this
    · have e2 := S.xe_val N ⟨t + 1, ht⟩
      rw [e2]
      have : S.xs N ⟨t + 1, ht⟩ ≤ ((N + 100 : ℤ) : ℝ) := by
        rcases (S.rng N _).1 ⟨⟨t + 1, ht⟩, rfl⟩ with ⟨k, hk, h⟩ | ⟨i, h⟩
        · rw [h]; push_cast; exact_mod_cast hk
        · obtain ⟨p, p1, p2, p3, p4⟩ := S.wp i
          rw [h]; have : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
          push_cast; linarith
      exact this.trans (Int.cast_le.2 (by omega))
  have r1 := (c2.ge (p + 1)).1 b1
  have r2 : S.C N t ≤ S.C N (t + 1) := by
    rcases c2 with ⟨k, k1, k2⟩ | ⟨q, k1, k2, k3⟩
    · rw [k2]; exact (c1.ge k).1 (by rw [← k1]; exact lt.le)
    · have := (c1.gt (q + 1)).1 (by push_cast; linarith)
      omega
  refine ⟨r2, by omega, fun ev => ?_⟩
  rcases c1 with ⟨k, k1, k2⟩ | ⟨q, k1, k2, k3⟩
  · have := (c2.lt k).1 (by rw [← k1]; exact lt)
    omega
  · omega

end Cols

/-- the cell `(u, z)` as a point -/
def cl (u : ℝ) (z : ℕ) : Pl := ((u, u ^ 2), ((z : ℝ), (z : ℝ) ^ 2))

/-- the linking cap `(x - m)² + (z - b₀)² - 4 + 3 s_i` -/
noncomputable def lk {r : ℕ} (m b0 : ℕ) (i : Fin r) : Pt r →ᵃ[ℝ] ℝ where
  toFun q := af 1 (-(2 * m)) 1 (-(2 * b0)) (m ^ 2 + b0 ^ 2 - 4) q.1 + 3 * q.2 i
  linear := (af 1 (-(2 * m)) 1 (-(2 * b0)) (m ^ 2 + b0 ^ 2 - 4)).linear.comp (LinearMap.fst ℝ Pl (Fin r → ℝ)) + (3 : ℝ) • (LinearMap.proj i).comp (LinearMap.snd ℝ Pl (Fin r → ℝ))
  map_vadd' p v := by
    show af 1 (-(2 * (m : ℝ))) 1 (-(2 * (b0 : ℝ))) (m ^ 2 + b0 ^ 2 - 4) (v.1 + p.1) + 3 * (v.2 i + p.2 i) = ((af 1 (-(2 * (m : ℝ))) 1 (-(2 * (b0 : ℝ))) (m ^ 2 + b0 ^ 2 - 4)).linear v.1 + 3 * v.2 i) + (af 1 (-(2 * (m : ℝ))) 1 (-(2 * (b0 : ℝ))) (m ^ 2 + b0 ^ 2 - 4) p.1 + 3 * p.2 i)
    have := (af 1 (-(2 * (m : ℝ))) 1 (-(2 * (b0 : ℝ))) (m ^ 2 + b0 ^ 2 - 4)).map_vadd p.1 v.1
    rw [vadd_eq_add, vadd_eq_add] at this
    rw [this]; ring

theorem lk_apply {r : ℕ} (m b0 : ℕ) (i : Fin r) (q : Pt r) : lk m b0 i q = (q.1.1.2 - 2 * m * q.1.1.1 + m ^ 2) + (q.1.2.2 - 2 * b0 * q.1.2.1 + b0 ^ 2) - 4 + 3 * q.2 i := by
  show af _ _ _ _ _ q.1 + 3 * q.2 i = _; rw [af_apply]; ring

/-- THE DATA OF THE LARGE HOSTS THAT DO NOT DEPEND ON `N_*`, with the properties that the text before Lemma `lem:facts` recalls from [MF, Appendix A] -/
structure Src (r : ℕ) extends Cols where
  /-- the window: centre `(k₀, b₀)`, half width `H = H' + 20 r + 20` -/
  H' : ℕ
  k0 : ℕ
  b0 : ℕ
  hk : H' + 20 * r + 20 + 10 < k0
  hb : H' + 20 * r + 20 < b0
  hL : k0 + (H' + 20 * r + 20) ≤ L ∧ b0 + (H' + 20 * r + 20) ≤ L
  /-- the arithmetic caps: functions on `A × B` that are `≤ 0` only at cells with `10 ≤ x ≤ L`, `2 ≤ z ≤ L`, and positive at the cells of the window; (S0) and (S1) for them -/
  KA : Type
  [fKA : Fintype KA]
  capA : KA → Pl →ᵃ[ℝ] ℝ
  A1 : ∀ k u (z : ℕ), toCols.IsCol u → capA k (cl u z) ≤ 0 → 10 ≤ u ∧ u ≤ L ∧ 2 ≤ z ∧ z ≤ L
  A2 : ∀ k u (z : ℕ), toCols.IsCol u → |u - k0| ≤ (H' + 20 * r + 20 : ℕ) → |(z : ℝ) - b0| ≤ (H' + 20 * r + 20 : ℕ) → 0 < capA k (cl u z)
  A3 : ∀ k k' u (z : ℕ), toCols.IsCol u → k ≠ k' → capA k (cl u z) < 0 → 0 < capA k' (cl u z)
  A4 : ∀ k k' u u' (z : ℕ), toCols.IsCol u → toCols.IsCol u' → u < u' → (∀ v, toCols.IsCol v → ¬ (u < v ∧ v < u')) → k ≠ k' → capA k (cl u z) < 0 → ¬ capA k' (cl u' z) < 0
  A5 : ∀ k k' u (z : ℕ), toCols.IsCol u → k ≠ k' → capA k (cl u z) < 0 → ¬ capA k' (cl u (z + 1)) < 0
  /-- `≤ 0` only at points of `A × B × [0,1]^r` whose components in `A` and in `B` are under the chords between the columns `k₀ ± H'` and the rows `b₀ ± H'` -/
  KU : Type
  [fKU : Fintype KU]
  capU : KU → Pt r →ᵃ[ℝ] ℝ
  U1 : ∀ N, L + 10 ≤ N → ∀ k (q : Pt r), q.1.1 ∈ Pg (toCols.xs N) → q.1.2 ∈ Pg (fun j : Fin (N + 101) => (j.val : ℝ)) → (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) → capU k q ≤ 0 →
    q.1.1.2 - 2 * k0 * q.1.1.1 + k0 ^ 2 - H' ^ 2 ≤ 0 ∧ q.1.2.2 - 2 * b0 * q.1.2.1 + b0 ^ 2 - H' ^ 2 ≤ 0
  /-- the linking caps: two for each `i`, with the centres `m = k₀ + H' + 10 j`, `1 ≤ j ≤ 2r` -/
  jj : Fin r × Bool → ℕ
  jinj : Function.Injective jj
  j1 : ∀ c, 1 ≤ jj c ∧ jj c ≤ 2 * r

namespace Src

variable {r : ℕ} (S : Src r)

instance : Fintype S.KA := S.fKA

instance : Fintype S.KU := S.fKU

abbrev W : ℕ := S.H' + 20 * r + 20

def ctr (c : Fin r × Bool) : ℕ := S.k0 + S.H' + 10 * S.jj c

/-- THE LARGE HOST for `N_* = N` -/
noncomputable def host (N : ℕ) (hN : S.L + 10 ≤ N) : Host r where
  N := N
  f := S.f
  f1 := S.f1
  xs := S.xs N
  mono := S.mono N
  int k hk := (S.rng N k).2 (Or.inl ⟨k, hk, rfl⟩)
  non i := by
    rcases (S.rng N _).1 ⟨i, rfl⟩ with h | ⟨j, h⟩
    · exact Or.inl h
    · right
      obtain ⟨p, p1, p2, p3, p4⟩ := S.wp j
      rw [h]; have : (p : ℝ) + 11 ≤ N := by exact_mod_cast (by omega : p + 11 ≤ N)
      linarith
  Kn := S.KA ⊕ Fr N S.f
  Ku := S.KU ⊕ (Fin r × Bool)
  capn := Sum.elim S.capA (fcap (S.xe N) (S.C N))
  capu := Sum.elim S.capU fun c => lk (S.ctr c) S.b0 c.1

variable {S} {N : ℕ} {hN : S.L + 10 ≤ N}

theorem cell_eq (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) : (S.host N hN).cell x z = cl (S.xs N x) z.val := rfl

theorem cell_eq' (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) : (S.host N hN).cell x z = ((S.xe N x.val, S.xe N x.val ^ 2), (((z.val : ℤ) : ℝ), ((z.val : ℤ) : ℝ) ^ 2)) := by
  rw [cell_eq, S.xe_val N x]; unfold cl; push_cast; rfl

theorem xe_lt {t t' : ℕ} (h : t < t') (h' : t' < N + 101 + S.f) : S.xe N t < S.xe N t' := by
  have e1 := S.xe_val N ⟨t, by omega⟩
  have e2 := S.xe_val N ⟨t', h'⟩
  rw [e1, e2]; exact S.mono N (Fin.lt_def.2 h)

/-! ### 2. The signs of the frame caps -/
theorem fr_sign (k : Fr N S.f) (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) :
    (fcap (S.xe N) (S.C N) k ((S.host N hN).cell x z) ≤ 0 → Np (S.C N) k x.val z.val) ∧ (fcap (S.xe N) (S.C N) k ((S.host N hN).cell x z) < 0 → Ng (S.C N) k x.val z.val) := by
  rw [cell_eq']
  have c := S.cod N x.val
  rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q
  · have := sD c (nn N (z0 + 1) + 1 + 4 * s + 2 * ((z0 + 1) % 2)) (z0 + 1) z.val
    constructor <;> intro h
    · have := this.1 h; simp only [Np]; omega
    · have := this.2 h; simp only [Ng]; omega
  · have := sD' c (nn N (z0 + 1) + 15 + 3 * ((z0 + 1) % 3)) (z0 + 1) z.val
    constructor <;> intro h
    · have := this.1 h; simp only [Np]; omega
    · have := this.2 h; simp only [Ng]; omega
  · have := sX' c (nn N (z0 + 2) + 24 + 3 * ((z0 + 2) % 4)) (z0 + 2) z.val
    constructor <;> intro h
    · have := this.1 h; simp only [Np]; omega
    · have := this.2 h; simp only [Ng]; omega
  · have t0' := t0.2
    have hx : x.val < N + 101 + S.f := x.2
    have l1 : S.xe N t0 < S.xe N (t0 + 1) := xe_lt (by omega) (by omega)
    have l2 : S.xe N (t0 + 1) < S.xe N (t0 + 2) := xe_lt (by omega) (by omega)
    have tr : (x.val = t0 ∨ x.val = t0 + 1 ∨ x.val = t0 + 2) ∨ (S.xe N x < S.xe N t0 ∨ S.xe N (t0 + 2) < S.xe N x) := by
      by_cases a : x.val < t0
      · exact Or.inr (Or.inl (xe_lt a (by omega)))
      · by_cases b : t0.val + 2 < x.val
        · exact Or.inr (Or.inr (xe_lt b hx))
        · left; omega
    have hy : S.xe N x = S.xe N t0 ∨ S.xe N x = S.xe N (t0 + 1) ∨ S.xe N x = S.xe N (t0 + 2) ∨ S.xe N x < S.xe N t0 ∨ S.xe N (t0 + 2) < S.xe N x := by
      rcases tr with (h | h | h) | h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr (Or.inl rfl)
      · rw [h]; exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have inj : ∀ t', t' < N + 101 + S.f → S.xe N x = S.xe N t' → x.val = t' := fun t' h' e => by
      rcases lt_trichotomy x.val t' with a | a | a
      · exact absurd e (xe_lt a h').ne
      · exact a
      · exact absurd e (xe_lt a hx).ne'
    have := sE l1 l2 (mm N (S.C N (t0 + 1)) + 1 + 4 * s + 2 * ((t0 + 1) % 2)) z.val hy
    constructor <;> intro h
    · simp only [Np]
      rcases this.1 h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩
      · have := inj _ (by omega) h2; left; exact ⟨h1, by omega⟩
      · have := inj _ (by omega) h2; left; exact ⟨h1, by omega⟩
      · have := inj _ (by omega) h2; left; exact ⟨h1, by omega⟩
      · have := inj _ (by omega) h2; right; exact ⟨h1, by omega⟩
    · simp only [Ng]
      obtain ⟨h1, h2⟩ := this.2.1 h
      have := inj _ (by omega) h2; exact ⟨h1, by omega⟩
  · have := sD c (i0 + 1) (mm N (2 * (i0 + 1)) + 15 + 3 * ((i0 + 1) % 3)) z.val
    constructor <;> intro h
    · have := this.1 h; simp only [Np]; omega
    · have := this.2 h; simp only [Ng]; omega
  · have := sX c (i0 + 2) (mm N (2 * (i0 + 2)) + 24 + 3 * ((i0 + 2) % 4)) z.val
    constructor <;> intro h
    · have := this.1 h; simp only [Np]; omega
    · have := this.2 h; simp only [Ng]; omega
  · fin_cases q
    · have := sL c (N + 40) (N + 45) z.val 15 1 (by norm_num) (by norm_num) 3 8 (by norm_num) (by norm_num)
      have e : fcap (S.xe N) (S.C N) (.l ⟨0, by norm_num⟩ : Fr N S.f) = qd 15 ((N + 40 : ℤ) : ℝ) ((N + 40 : ℤ) : ℝ) 1 ((N + 45 : ℤ) : ℝ) ((N + 45 : ℤ) : ℝ) (-64) := rfl
      have ck := (S.ok N hN).c x.val x.2
      constructor <;> intro h
      · have t2 := this.2.2 (by norm_num) (by rw [← e]; exact h); have := this.1 (by rw [← e]; exact h); show _ ∧ _; omega
      · have := this.2.1 (by rw [← e]; exact h); show _ ∧ _; omega
    · have := sL c (N + 48) (N + 45) z.val (15 / 4) 1 (by norm_num) (by norm_num) 5 8 (by norm_num) (by norm_num)
      have e : fcap (S.xe N) (S.C N) (.l ⟨1, by norm_num⟩ : Fr N S.f) = qd 15 ((N + 48 : ℤ) : ℝ) ((N + 48 : ℤ) : ℝ) 4 ((N + 45 : ℤ) : ℝ) ((N + 45 : ℤ) : ℝ) (-256) := rfl
      have ck := (S.ok N hN).c x.val x.2
      rw [qd_apply] at this
      constructor <;> intro h
      · have t2 := this.2.2 (by norm_num) (by rw [e, qd_apply] at h; linarith); have := this.1 (by rw [e, qd_apply] at h; linarith); show _ ∧ _; omega
      · have := this.2.1 (by rw [e, qd_apply] at h; linarith); show _ ∧ _; omega
    · have := sL c (N + 47) (N + 56) z.val 1 15 (by norm_num) (by norm_num) 8 3 (by norm_num) (by norm_num)
      have e : fcap (S.xe N) (S.C N) (.l ⟨2, by norm_num⟩ : Fr N S.f) = qd 1 ((N + 47 : ℤ) : ℝ) ((N + 47 : ℤ) : ℝ) 15 ((N + 56 : ℤ) : ℝ) ((N + 56 : ℤ) : ℝ) (-64) := rfl
      have ck := (S.ok N hN).c x.val x.2
      rw [qd_apply] at this
      have key : ∀ ε : ℝ, 0 ≤ ε → fcap (S.xe N) (S.C N) (.l ⟨2, by norm_num⟩ : Fr N S.f) ((S.xe N x.val, S.xe N x.val ^ 2), (((z.val : ℤ) : ℝ), ((z.val : ℤ) : ℝ) ^ 2)) ≤ -ε → 54 + (N : ℤ) ≤ z.val ∧ (z.val : ℤ) ≤ N + 58 := fun ε e0 h => by
        rw [e, qd_apply] at h
        have h2 : ((z.val : ℤ) - (N + 56) : ℝ) ^ 2 < 3 ^ 2 := by push_cast at h ⊢; nlinarith [sq_nonneg (S.xe N x.val - (N + 47))]
        have a := abs_lt.1 (abs_lt_of_sq_lt_sq h2 (by norm_num))
        have a1 : ((N + 53 : ℤ) : ℝ) < ((z.val : ℤ) : ℝ) := by push_cast at a ⊢; linarith
        have a2 : ((z.val : ℤ) : ℝ) < ((N + 59 : ℤ) : ℝ) := by push_cast at a ⊢; linarith
        have := Int.cast_lt.1 a1; have := Int.cast_lt.1 a2; omega
      constructor <;> intro h
      · have k := key 0 le_rfl (by rw [neg_zero]; exact h)
        have := this.1 (by rw [e, qd_apply] at h; linarith); show _ ∧ _; omega
      · have k := key 0 le_rfl (by rw [neg_zero]; exact h.le)
        have := this.2.1 (by rw [e, qd_apply] at h; linarith); show _ ∧ _; omega

end Src

end PL.N2.Ex

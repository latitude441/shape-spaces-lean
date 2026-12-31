/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RestrictNoNames.Rows

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
B = the polygon with the vertices (r, r^2), r = 0..M, M >= 4 (`InB`); K = B x [0,1]^r. Let v -> L v + o and v -> L' v + o' be inverse affine maps that send K into K. Then the B-part of L v + o depends on the B-part of v only, and it is the identity or the mirror r -> M - r.

THE AFFINE AUTOMORPHISMS OF THE BODY (polygon on the parabola) x (cube) KEEP THE POLYGON PART: identity or mirror.
An affine bijection of K keeps the extreme points (`Ex`). At an extreme point each cube coordinate is 0 or 1. So for each j the j-th cube coordinate of the image of (rho, rho^2, 0) is 0 or 1 for rho = 0..4; a polynomial of degree 2 with this property is constant. So the cube part of the image does not depend on the B-part; the same holds for the inverse map. So for z in B there is a z0 in B with image (z, d) of (z0, 0), d = the cube part of o. Then the image (z, d) + L e_j of (z0, e_j) is in K. So B + b_j is in B for the B-part b_j of L e_j; B is bounded, so b_j = 0. Now `sym_rows` applies to the B-part.

Notes on the statements. No cited theorem.

=== STATEMENTS
* dec, cube, body : THE AFFINE AUTOMORPHISMS OF THE BODY (polygon on the parabola) x (cube) KEEP THE POLYGON PART: identity or mirror. B = the polygon with the vertices (r, r^2), r = 0..M, M >= 4 (`InB`); K = B x [0,1]^r. Let v -> L v + o and v -> L' v + o' be inverse affine maps that send K into K. Then the B-part of L v + o depends on the B-part of v only, and it is the identity or the mirror r -> M - r.
* quad01 : a polynomial of degree 2 with the values 0, 1 at five places is constant
-/

/-! # Symmetry exact any dim: rows

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Ng

namespace PT4.Syd.Rw

variable {r M : ℕ}

abbrev VK (r : ℕ) : Type := ℝ × ℝ × (Fin r → ℝ)

def KK (M : ℕ) (v : VK r) : Prop := InB M v.1 v.2.1 ∧ ∀ j, 0 ≤ v.2.2 j ∧ v.2.2 j ≤ 1

/-- extreme points -/
def Ex (M : ℕ) (v : VK r) : Prop := KK M v ∧ ∀ u, KK M (v + u) → KK M (v - u) → u = 0

theorem Ex.map {L L' : VK r →ₗ[ℝ] VK r} {o o' : VK r} (i1 : ∀ v, L' (L v + o) + o' = v) (i2 : ∀ v, L (L' v + o') + o = v) (h : ∀ v, KK M v → KK M (L v + o)) (h' : ∀ v, KK M v → KK M (L' v + o')) {v : VK r} (E : Ex M v) : Ex M (L v + o) := by
  refine ⟨h v E.1, fun u a b => ?_⟩
  have a1 := h' _ a
  have b1 := h' _ b
  have e1 : L' (L v + o + u) + o' = v + L' u := by rw [map_add, add_right_comm, i1]
  have e2 : L' (L v + o - u) + o' = v - L' u := by rw [map_sub, sub_add_eq_add_sub, i1]
  rw [e1] at a1; rw [e2] at b1
  have z := E.2 _ a1 b1
  have q := i2 (L v + o + u)
  rw [map_add L', z, add_zero, i2] at q
  exact (left_eq_add.1 q)

theorem Ex.w01 {v : VK r} (E : Ex M v) (j : Fin r) : v.2.2 j = 0 ∨ v.2.2 j = 1 := by
  by_contra k
  push Not at k
  obtain ⟨a, b⟩ := E.1.2 j
  have a' := lt_of_le_of_ne a (Ne.symm k.1)
  have b' := lt_of_le_of_ne b k.2
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ v.2.2 j ∧ e ≤ 1 - v.2.2 j := ⟨min (v.2.2 j) (1 - v.2.2 j), lt_min a' (by linarith), min_le_left _ _, min_le_right _ _⟩
  have key : ∀ s : ℝ, |s| ≤ e → KK M (v + (0, 0, Pi.single j s)) := fun s hs => by
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    refine ⟨by simpa using E.1.1, fun i => ?_⟩
    show 0 ≤ v.2.2 i + (Pi.single j s : Fin r → ℝ) i ∧ v.2.2 i + (Pi.single j s : Fin r → ℝ) i ≤ 1
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same]; constructor <;> linarith
    · rw [Pi.single_eq_of_ne h, add_zero]; exact E.1.2 i
  have := E.2 (0, 0, Pi.single j e) (key e (abs_of_pos e0).le) (by
    have := key (-e) (by rw [abs_neg, abs_of_pos e0])
    have q : v - ((0 : ℝ), (0 : ℝ), (Pi.single j e : Fin r → ℝ)) = v + (0, 0, Pi.single j (-e)) := by rw [sub_eq_add_neg]; congr 1; ext <;> simp [Pi.single_neg]
    rw [q]; exact this)
  have := congrFun (congrArg (fun v : VK r => v.2.2) this) j
  simp at this; exact e0.ne' this

theorem ver {ρ : ℕ} (hM : 4 ≤ M) (hρ : ρ ≤ M) : InB M (ρ : ℝ) ((ρ : ℝ) ^ 2) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · have : (0 : ℝ) ≤ ((ρ : ℝ) - s) * ((ρ : ℝ) - s - 1) := by
      rcases Nat.lt_or_ge s ρ with q | q
      · have : (s : ℝ) + 1 ≤ ρ := by exact_mod_cast q
        exact mul_nonneg (by linarith) (by linarith)
      · have : (ρ : ℝ) ≤ s := by exact_mod_cast q
        nlinarith
    nlinarith
  · have : (ρ : ℝ) ≤ M := by exact_mod_cast hρ
    have p : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    nlinarith

theorem ex_ver {ρ : ℕ} (hM : 4 ≤ M) (hρ : ρ ≤ M) : Ex M ((ρ : ℝ), (ρ : ℝ) ^ 2, (0 : Fin r → ℝ)) := by
  refine ⟨⟨ver hM hρ, fun j => by simp⟩, fun u a b => ?_⟩
  have m4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have w : u.2.2 = 0 := funext fun j => by
    have := (a.2 j).1; have := (b.2 j).1
    simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at *
    linarith
  obtain ⟨a1, a2⟩ := a.1
  obtain ⟨b1, b2⟩ := b.1
  change ∀ s : ℕ, s < M → (2 * (s : ℝ) + 1) * (ρ + u.1) - s * (s + 1) ≤ (ρ : ℝ) ^ 2 + u.2.1 at a1
  change (ρ : ℝ) ^ 2 + u.2.1 ≤ M * (ρ + u.1) at a2
  change ∀ s : ℕ, s < M → (2 * (s : ℝ) + 1) * (ρ - u.1) - s * (s + 1) ≤ (ρ : ℝ) ^ 2 - u.2.1 at b1
  change (ρ : ℝ) ^ 2 - u.2.1 ≤ M * (ρ - u.1) at b2
  have lo : ρ < M → u.2.1 = (2 * (ρ : ℝ) + 1) * u.1 := fun h => by have := a1 ρ h; have := b1 ρ h; nlinarith
  have up : 0 < ρ → u.2.1 = (2 * (ρ : ℝ) - 1) * u.1 := fun h => by
    obtain ⟨k, rfl⟩ : ∃ k, ρ = k + 1 := ⟨ρ - 1, by omega⟩
    have := a1 k (by omega); have := b1 k (by omega)
    push_cast at *; nlinarith
  have u1 : u.1 = 0 := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · have l := lo (by omega)
      rw [h] at l a2 b2; push_cast at l a2 b2
      have e : (M - 1) * u.1 = 0 := by nlinarith
      exact (mul_eq_zero.1 e).resolve_left (by linarith)
    · have l := up h
      rcases Nat.lt_or_ge ρ M with q | q
      · have := lo q; linarith
      · have e : ρ = M := le_antisymm hρ q
        have eR : (ρ : ℝ) = M := by exact_mod_cast e
        rw [eR] at l a2 b2
        have e : (M - 1) * u.1 = 0 := by nlinarith
        exact (mul_eq_zero.1 e).resolve_left (by linarith)
  have u2 : u.2.1 = 0 := by
    rcases Nat.eq_zero_or_pos ρ with h | h
    · rw [lo (by omega), u1, mul_zero]
    · rw [up h, u1, mul_zero]
  exact Prod.ext u1 (Prod.ext u2 w)

/-- a polynomial of degree 2 with the values 0, 1 at five places is constant -/
theorem quad01 {c0 c1 c2 : ℝ} (h : ∀ ρ : ℕ, ρ ≤ 4 → c0 + c1 * ρ + c2 * (ρ : ℝ) ^ 2 = 0 ∨ c0 + c1 * ρ + c2 * (ρ : ℝ) ^ 2 = 1) : c1 = 0 ∧ c2 = 0 := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega); have h4 := h 4 (by omega)
  push_cast at h0 h1 h2 h3 h4
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> first
    | (constructor <;> linarith)
    | (exfalso; linarith)

theorem dec (v : VK r) : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : Fin r → ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : Fin r → ℝ)) + ((0 : ℝ), (0 : ℝ), v.2.2) := by ext <;> simp

/-- the cube part of the image does not depend on the polygon part -/
theorem cube {L L' : VK r →ₗ[ℝ] VK r} {o o' : VK r} (hM : 4 ≤ M) (i1 : ∀ v, L' (L v + o) + o' = v) (i2 : ∀ v, L (L' v + o') + o = v) (h : ∀ v, KK M v → KK M (L v + o)) (h' : ∀ v, KK M v → KK M (L' v + o')) :
    ∀ a b : ℝ, (L (a, b, 0)).2.2 = 0 := by
  have key : ∀ j, (L (1, 0, 0)).2.2 j = 0 ∧ (L (0, 1, 0)).2.2 j = 0 := fun j => quad01 (c0 := o.2.2 j) fun ρ hρ => by
    have := ((ex_ver (r := r) hM (hρ.trans hM)).map i1 i2 h h').w01 j
    rw [dec ((ρ : ℝ), (ρ : ℝ) ^ 2, (0 : Fin r → ℝ))] at this
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [show L ((0 : ℝ), (0 : ℝ), (0 : Fin r → ℝ)) = 0 from map_zero L] at this
    simp only [Prod.snd_zero, Pi.zero_apply, add_zero] at this
    rcases this with q | q
    · left; linarith
    · right; linarith
  intro a b
  funext j
  rw [dec (a, b, (0 : Fin r → ℝ))]
  simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (key j).1, (key j).2]
  rw [show L ((0 : ℝ), (0 : ℝ), (0 : Fin r → ℝ)) = 0 from map_zero L]; simp

/-- THE POLYGON PART OF AN AFFINE AUTOMORPHISM OF K -/
theorem body {L L' : VK r →ₗ[ℝ] VK r} {o o' : VK r} (hM : 4 ≤ M) (i1 : ∀ v, L' (L v + o) + o' = v) (i2 : ∀ v, L (L' v + o') + o = v) (h : ∀ v, KK M v → KK M (L v + o)) (h' : ∀ v, KK M v → KK M (L' v + o')) :
    (∀ w : Fin r → ℝ, (L (0, 0, w)).1 = 0 ∧ (L (0, 0, w)).2.1 = 0) ∧
      ((o.1 = 0 ∧ (L (1, 0, 0)).1 = 1 ∧ (L (0, 1, 0)).1 = 0 ∧ o.2.1 = 0 ∧ (L (1, 0, 0)).2.1 = 0 ∧ (L (0, 1, 0)).2.1 = 1) ∨
        (o.1 = M ∧ (L (1, 0, 0)).1 = -1 ∧ (L (0, 1, 0)).1 = 0 ∧ o.2.1 = (M : ℝ) ^ 2 ∧ (L (1, 0, 0)).2.1 = -2 * M ∧ (L (0, 1, 0)).2.1 = 1)) := by
  have C := cube hM i1 i2 h h'
  have C' := cube hM i2 i1 h' h
  have B0 : InB M (0 : ℝ) (0 : ℝ) := by have := ver (ρ := 0) hM (by omega); simpa using this
  have K0 : KK M (0 : VK r) := ⟨B0, fun j => by simp⟩
  have d01 : ∀ j, 0 ≤ o.2.2 j ∧ o.2.2 j ≤ 1 := by have := (h 0 K0).2; simpa using this
  -- the point of B over z
  have pre : ∀ y1 y2, InB M y1 y2 → ∃ z1 z2, InB M z1 z2 ∧ L (z1, z2, 0) + o = (y1, y2, o.2.2) := fun y1 y2 hy => by
    have k := h' (y1, y2, o.2.2) ⟨hy, d01⟩
    have c0 : (L' (y1, y2, o.2.2) + o').2.2 = 0 := by
      have e1 := i1 0
      rw [map_zero, zero_add] at e1
      have e2 : (L' (y1, y2, o.2.2) + o') = L' (y1 - o.1, y2 - o.2.1, 0) + (L' o + o') := by
        rw [← add_assoc, ← map_add]; congr 2; ext <;> simp
      rw [e2, e1, add_zero, C']
    refine ⟨(L' (y1, y2, o.2.2) + o').1, (L' (y1, y2, o.2.2) + o').2.1, k.1, ?_⟩
    have : ((L' (y1, y2, o.2.2) + o').1, (L' (y1, y2, o.2.2) + o').2.1, (0 : Fin r → ℝ)) = L' (y1, y2, o.2.2) + o' := by rw [← c0]
    rw [this, i2]
  have sh : ∀ j y1 y2, InB M y1 y2 → InB M (y1 + (L (0, 0, Pi.single j 1)).1) (y2 + (L (0, 0, Pi.single j 1)).2.1) := fun j y1 y2 hy => by
    obtain ⟨z1, z2, hz, e⟩ := pre y1 y2 hy
    have k := (h (z1, z2, Pi.single j 1) ⟨hz, fun i => by
      show 0 ≤ (Pi.single j 1 : Fin r → ℝ) i ∧ (Pi.single j 1 : Fin r → ℝ) i ≤ 1
      by_cases q : i = j
      · subst q; simp
      · simp [Pi.single_eq_of_ne q]⟩).1
    have e2 : L (z1, z2, Pi.single j 1) + o = (y1, y2, o.2.2) + L (0, 0, Pi.single j 1) := by
      rw [← e, add_right_comm, ← map_add]; congr 2; ext <;> simp
    rw [e2] at k; exact k
  have b0 : ∀ j, (L (0, 0, Pi.single j 1)).1 = 0 ∧ (L (0, 0, Pi.single j 1)).2.1 = 0 := fun j => by
    have p := sh j 0 0 B0
    have q := sh j M ((M : ℝ) ^ 2) (ver hM le_rfl)
    have p1 := (p.bd (by omega)).1
    have q1 := (q.bd (by omega)).2
    have e1 : (L (0, 0, Pi.single j 1)).1 = 0 := by linarith
    have p2 := p.1 0 (by omega)
    have p3 := p.2
    rw [e1] at p2 p3
    push_cast at p2
    exact ⟨e1, by linarith⟩
  have bw : ∀ w : Fin r → ℝ, (L (0, 0, w)).1 = 0 ∧ (L (0, 0, w)).2.1 = 0 := fun w => by
    have e : ((0 : ℝ), (0 : ℝ), w) = ∑ j, w j • ((0 : ℝ), (0 : ℝ), (Pi.single j 1 : Fin r → ℝ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
      · simp [Prod.fst_sum]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    constructor
    · rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun j _ => by rw [map_smul, Prod.smul_fst, (b0 j).1, smul_zero]
    · rw [Prod.snd_sum, Prod.fst_sum]; exact Finset.sum_eq_zero fun j _ => by rw [map_smul, Prod.smul_snd, Prod.smul_fst, (b0 j).2, smul_zero]
  have f1 : ∀ a b : ℝ, (L (a, b, 0) + o).1 = o.1 + (L (1, 0, 0)).1 * a + (L (0, 1, 0)).1 * b := fun a b => by
    rw [dec (a, b, (0 : Fin r → ℝ))]
    simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [show L ((0 : ℝ), (0 : ℝ), (0 : Fin r → ℝ)) = 0 from map_zero L]; simp; ring
  have f2 : ∀ a b : ℝ, (L (a, b, 0) + o).2.1 = o.2.1 + (L (1, 0, 0)).2.1 * a + (L (0, 1, 0)).2.1 * b := fun a b => by
    rw [dec (a, b, (0 : Fin r → ℝ))]
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [show L ((0 : ℝ), (0 : ℝ), (0 : Fin r → ℝ)) = 0 from map_zero L]; simp; ring
  refine ⟨bw, sym_rows hM (fun ρ hρ => ?_) fun q hq => ?_⟩
  · have := (h _ (ex_ver (r := r) hM hρ).1).1
    rwa [f1, f2] at this
  · obtain ⟨z1, z2, hz, e⟩ := pre q ((q : ℝ) ^ 2) (ver hM hq)
    exact ⟨z1, z2, hz, by rw [← f1, e], by rw [← f2, e]⟩

end PT4.Syd.Rw

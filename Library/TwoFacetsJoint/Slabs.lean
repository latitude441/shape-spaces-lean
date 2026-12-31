/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.GeneralCut
public import Library.TwoPolygonsJoint.Frames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Fam F x l Z`: a family of polytopes with one table Z and with vertices and facet forms in the class F. `Slab F h D D'`: such a family in R x R^n in which the lists (0, D) and (h(D'), D') are the vertices of two disjoint facets, with the forms s and h - s.

Slabs over a class of functions.
Let k be the sum of the vertices of K. Move the second slab by L(s, v) = (h(v) + r s, v + s c) with c = N k, r = N h(k) + 1. Then L takes (0, K) to (h(K), K), and a vertex w' of the second slab outside K goes to the other side of the hyperplane of K. A facet form phi of the first slab, phi not K, is positive at the inner point (h(k), k) of K, so for large N it is positive at L(w'); in the same way with the forms of the second slab. N is an explicit function of the class. `glue_pol2` gives the union, and the map (s, v) -> (rho s, v + s d) with d = -c/(1 + r), rho = 1/(1 + r) puts the end D' back to its place.

Notes on the statements. n is any number >= 2 (n = 4 in the text); a body is a list of vectors of R^n with h > 0, that is, the points v/h(v) of the plane h = 1. F is a class `FunCls` (closed under algebraic constants, sum, product, inverse, root), for example the explicit or the continuous functions. No cited theorem.

=== STATEMENTS
* Fam, Slab, trans, symm, rel : Slabs over a class of functions. `Fam F x l Z`: a family of polytopes with one table Z and with vertices and facet forms in the class F. `Slab F h D D'`: such a family in R x R^n in which the lists (0, D) and (h(D'), D') are the vertices of two disjoint facets, with the forms s and h - s.
* big : One large factor for finitely many conditions
-/

/-! # Two facets joint: slabs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc

section lin

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m}

theorem pol_lin (P : Pol x l) (A : EV m ≃ₗ[ℝ] EV m) (B : EV m → EV m) (hB : ∀ p q, B p ⬝ᵥ A q = p ⬝ᵥ q) : Pol (fun v => A (x v)) (fun f => B (l f)) := by
  classical
  have At : ∀ y : EV m, ∃ y', ∀ q, y' ⬝ᵥ q = y ⬝ᵥ A q := fun y => ⟨y ᵥ* LinearMap.toMatrix' (A : EV m →ₗ[ℝ] EV m), fun q => by
    rw [← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]; rfl⟩
  have ex : ∀ {p p' : EV m}, (∀ q, p ⬝ᵥ A q = p' ⬝ᵥ A q) → p = p' := fun {p p'} h => by
    refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
    have := h (A.symm (p - p'))
    rw [A.apply_symm_apply] at this
    rw [sub_dotProduct, this, sub_self]
  refine ⟨fun f v => by rw [hB]; exact P.nn f v, ?_, fun f => ?_, fun v y h => ?_, fun f y h => ?_, fun v w c h => ?_, fun f g c h => ?_, fun y h => ?_⟩
  · obtain ⟨p, hp⟩ := P.pos; exact ⟨B p, fun v => by rw [hB]; exact hp v⟩
  · obtain ⟨v, hv⟩ := P.nz f; exact ⟨v, by rw [hB]; exact hv⟩
  · obtain ⟨c, hc⟩ := P.kv v (A.symm y) fun f hf => by
      have := h f (by rw [hB]; exact hf)
      rw [← hB, A.apply_symm_apply]; exact this
    exact ⟨c, by rw [← A.map_smul, ← hc, A.apply_symm_apply]⟩
  · obtain ⟨y', hy'⟩ := At y
    obtain ⟨c, hc⟩ := P.kf f y' fun v hv => by rw [hy']; exact h v (by rw [hB]; exact hv)
    exact ⟨c, ex fun q => by rw [← hy', hc, smul_dotProduct, smul_dotProduct, hB]⟩
  · exact P.iv v w c (A.injective (by rw [A.map_smul]; exact h))
  · refine P.jf f g c (sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_))
    rw [sub_dotProduct, ← hB, h, smul_dotProduct, smul_dotProduct, hB, sub_self]
  · obtain ⟨c, c0, hc⟩ := P.comp (A.symm y) fun f => by rw [← hB, A.apply_symm_apply]; exact h f
    refine ⟨c, c0, ?_⟩
    rw [← A.apply_symm_apply y, hc, map_sum]
    exact Finset.sum_congr rfl fun v _ => A.map_smul _ _

theorem pol_reix (P : Pol x l) {V' Φ' : Type} [Fintype V'] [Fintype Φ'] (e : V' ≃ V) (e' : Φ' ≃ Φ) : Pol (fun v => x (e v)) (fun f => l (e' f)) := by
  refine ⟨fun f v => P.nn _ _, ?_, fun f => ?_, fun v y h => P.kv _ y fun f hf => ?_, fun f y h => P.kf _ y fun v hv => ?_, fun v w c h => e.injective (P.iv _ _ c h), fun f g c h => e'.injective (P.jf _ _ c h), fun y h => ?_⟩
  · obtain ⟨p, hp⟩ := P.pos; exact ⟨p, fun v => hp _⟩
  · obtain ⟨v, hv⟩ := P.nz (e' f); exact ⟨e.symm v, by rw [e.apply_symm_apply]; exact hv⟩
  · have := h (e'.symm f); rw [e'.apply_symm_apply] at this; exact this hf
  · have := h (e.symm v); rw [e.apply_symm_apply] at this; exact this hv
  · obtain ⟨c, c0, hc⟩ := P.comp y fun f => by have := h (e'.symm f); rw [e'.apply_symm_apply] at this; exact this
    exact ⟨fun v => c (e v), fun v => c0 _, by rw [hc]; exact (Equiv.sum_comp e fun v => c v • x v).symm⟩

theorem pol_scale (P : Pol x l) {k : V → ℝ} {a : Φ → ℝ} (hk : ∀ v, 0 < k v) (ha : ∀ f, 0 < a f) : Pol (fun v => k v • x v) (fun f => a f • l f) := by
  have ev : ∀ f v, (a f • l f) ⬝ᵥ (k v • x v) = a f * (k v * (l f ⬝ᵥ x v)) := fun f v => by rw [smul_dotProduct, dotProduct_smul]; rfl
  have z : ∀ f v, l f ⬝ᵥ x v = 0 → (a f • l f) ⬝ᵥ (k v • x v) = 0 := fun f v h => by rw [ev, h, mul_zero, mul_zero]
  refine ⟨fun f v => by rw [ev]; exact mul_nonneg (ha f).le (mul_nonneg (hk v).le (P.nn f v)), ?_, fun f => ?_, fun v y h => ?_, fun f y h => ?_, fun v w c h => ?_, fun f g c h => ?_, fun y h => ?_⟩
  · obtain ⟨p, hp⟩ := P.pos; exact ⟨p, fun v => by rw [dotProduct_smul]; exact mul_pos (hk v) (hp v)⟩
  · obtain ⟨v, hv⟩ := P.nz f; exact ⟨v, by rw [ev]; exact mul_pos (ha f) (mul_pos (hk v) hv)⟩
  · obtain ⟨c, hc⟩ := P.kv v y fun f hf => by
      have := h f (z f v hf); rw [smul_dotProduct, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (ha f).ne'
    exact ⟨c * (k v)⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ (hk v).ne']; exact hc⟩
  · obtain ⟨c, hc⟩ := P.kf f y fun v hv => by
      have := h v (z f v hv); rw [dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (hk v).ne'
    exact ⟨c * (a f)⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ (ha f).ne']; exact hc⟩
  · refine P.iv v w ((k w)⁻¹ * (c * k v)) ?_
    rw [mul_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (hk w).ne', one_smul]
  · refine P.jf f g ((a g)⁻¹ * (c * a f)) ?_
    rw [mul_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (ha g).ne', one_smul]
  · obtain ⟨c, c0, hc⟩ := P.comp y fun f => by
      have := h f; rw [smul_dotProduct, smul_eq_mul] at this
      exact (mul_nonneg_iff_of_pos_left (ha f)).1 this
    refine ⟨fun v => c v * (k v)⁻¹, fun v => mul_nonneg (c0 v) (inv_pos.2 (hk v)).le, ?_⟩
    rw [hc]; exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, inv_mul_cancel_right₀ (hk v).ne']

end lin

section up

variable {n : ℕ}

/-- the vector (s, v) -/
def up (s : ℝ) (v : EV n) : EV (n + 1) := Fin.cons s v

theorem up_dot (s t : ℝ) (v w : EV n) : up s v ⬝ᵥ up t w = s * t + v ⬝ᵥ w := by
  unfold up dotProduct; rw [Fin.sum_univ_succ]; simp

theorem up_eta (u : EV (n + 1)) : up (u 0) (Fin.tail u) = u := Fin.cons_self_tail u

theorem up_add (s t : ℝ) (v w : EV n) : up s v + up t w = up (s + t) (v + w) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up]

theorem up_smul (c s : ℝ) (v : EV n) : c • up s v = up (c * s) (c • v) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up]

theorem up_inj {s t : ℝ} {v w : EV n} (h : up s v = up t w) : s = t ∧ v = w := by
  unfold up at h
  exact ⟨by simpa using congrFun h 0, by funext i; simpa using congrFun h i.succ⟩

/-- the map (s, v) -> (r s + a.v, v + s c) -/
def T0 (r : ℝ) (a c : EV n) (u : EV (n + 1)) : EV (n + 1) := up (r * u 0 + a ⬝ᵥ Fin.tail u) (Fin.tail u + u 0 • c)

/-- the inverse, k = 1/(r - a.c) -/
def Ti (k : ℝ) (a c : EV n) (u : EV (n + 1)) : EV (n + 1) := up (k * (u 0 - a ⬝ᵥ Fin.tail u)) (Fin.tail u - (k * (u 0 - a ⬝ᵥ Fin.tail u)) • c)

/-- the map of the forms -/
def Tb (k : ℝ) (a c : EV n) (u : EV (n + 1)) : EV (n + 1) := up (k * (u 0 - Fin.tail u ⬝ᵥ c)) (Fin.tail u - (k * (u 0 - Fin.tail u ⬝ᵥ c)) • a)

@[simp] theorem up_zero (s : ℝ) (v : EV n) : up s v 0 = s := by simp [up]

@[simp] theorem up_tail (s : ℝ) (v : EV n) : Fin.tail (up s v) = v := by simp [up]

theorem T0_up (r : ℝ) (a c v : EV n) (s : ℝ) : T0 r a c (up s v) = up (r * s + a ⬝ᵥ v) (v + s • c) := by simp [T0]

theorem Tb_up (k : ℝ) (a c v : EV n) (s : ℝ) : Tb k a c (up s v) = up (k * (s - v ⬝ᵥ c)) (v - (k * (s - v ⬝ᵥ c)) • a) := by simp [Tb]

theorem sbb (r : ℝ) (h : EV n) : h - (-r) • h = (1 + r) • h := by rw [neg_smul, sub_neg_eq_add, add_smul, one_smul]

/-- the map as a linear equivalence -/
def Te (r k : ℝ) (a c : EV n) (h : k * (r - a ⬝ᵥ c) = 1) : EV (n + 1) ≃ₗ[ℝ] EV (n + 1) where
  toFun := T0 r a c
  invFun := Ti k a c
  map_add' u w := by
    rw [← up_eta u, ← up_eta w, up_add, T0_up, T0_up, T0_up, up_add, dotProduct_add, add_smul]
    congr 1
    · ring
    · abel
  map_smul' t u := by
    rw [← up_eta u, up_smul, T0_up, T0_up, RingHom.id_apply, up_smul, dotProduct_smul, smul_add, smul_smul, smul_eq_mul]
    congr 1; ring
  left_inv u := by
    rw [← up_eta u, T0_up]
    have : k * (r * u 0 + a ⬝ᵥ Fin.tail u - a ⬝ᵥ (Fin.tail u + u 0 • c)) = u 0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linear_combination u 0 * h
    simp only [Ti, up_zero, up_tail]
    rw [this, add_sub_cancel_right]
  right_inv u := by
    simp only [Ti]
    rw [T0_up, sub_add_cancel, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have : r * (k * (u 0 - a ⬝ᵥ Fin.tail u)) + (a ⬝ᵥ Fin.tail u - k * (u 0 - a ⬝ᵥ Fin.tail u) * a ⬝ᵥ c) = u 0 := by linear_combination (u 0 - a ⬝ᵥ Fin.tail u) * h
    rw [this, up_eta]

theorem Tb_dot {r k : ℝ} {a c : EV n} (h : k * (r - a ⬝ᵥ c) = 1) (p q : EV (n + 1)) : Tb k a c p ⬝ᵥ Te r k a c h q = p ⬝ᵥ q := by
  show Tb k a c p ⬝ᵥ T0 r a c q = _
  conv_rhs => rw [← up_eta p, ← up_eta q, up_dot]
  unfold Tb T0
  rw [up_dot, sub_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  linear_combination (p 0 - Fin.tail p ⬝ᵥ c) * q 0 * h

end up

section slab

variable {S : Type} (F : Set (S → ℝ))

/-- a family of vectors in the class -/
def CV {m : ℕ} (u : S → EV m) : Prop := ∀ a, (fun y => u y a) ∈ F

/-- a family of polytopes with one table, in the class -/
structure Fam {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] (x : S → W → EV m) (l : S → Φ → EV m) (Z : Φ → W → Prop) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f w, l y f ⬝ᵥ x y w = 0 ↔ Z f w
  xr : ∀ w, CV F fun y => x y w
  lr : ∀ f, CV F fun y => l y f

/-- the data of a slab: the ends are the facets f0 (list e) and f1 (list e') -/
structure SlabD {n : ℕ} (h : S → EV n) {V V' : Type} (D : S → V → EV n) (D' : S → V' → EV n) {W Φ : Type} [Fintype W] [Fintype Φ] (x : S → W → EV (n + 1)) (l : S → Φ → EV (n + 1)) (Z : Φ → W → Prop)
    (e : V → W) (e' : V' → W) (f0 f1 : Φ) : Prop where
  fam : Fam F x l Z
  x0 : ∀ y v, x y (e v) = up 0 (D y v)
  x1 : ∀ y v, x y (e' v) = up (h y ⬝ᵥ D' y v) (D' y v)
  l0 : ∀ y, l y f0 = up 1 0
  l1 : ∀ y, l y f1 = up (-1) (h y)
  z0 : ∀ w, Z f0 w ↔ ∃ v, w = e v
  z1 : ∀ w, Z f1 w ↔ ∃ v, w = e' v
  ne : f0 ≠ f1
  dj : ∀ v, ¬ Z f0 (e' v)
  i0 : Function.Injective e
  i1 : Function.Injective e'

/-- D ~ D' -/
def Slab {n : ℕ} (h : S → EV n) {V V' : Type} (D : S → V → EV n) (D' : S → V' → EV n) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV (n + 1)) (l : S → Φ → EV (n + 1)) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ), SlabD F h D D' x l Z e e' f0 f1

variable {F} (hF : FunCls F)

include hF

theorem cls_nat (k : ℤ) : (fun _ : S => (k : ℝ)) ∈ F := hF.con _ (isAlgebraic_intCast k)

theorem cls_zero : (fun _ : S => (0 : ℝ)) ∈ F := by simpa using cls_nat hF 0

theorem cls_one : (fun _ : S => (1 : ℝ)) ∈ F := by simpa using cls_nat hF 1

theorem CV.add {m : ℕ} {u w : S → EV m} (h : CV F u) (h' : CV F w) : CV F fun y => u y + w y := fun a => hF.add _ (h a) _ (h' a)

theorem CV.smul {m : ℕ} {r : S → ℝ} {u : S → EV m} (h : r ∈ F) (h' : CV F u) : CV F fun y => r y • u y := fun a => hF.mul _ h _ (h' a)

theorem CV.sub {m : ℕ} {u w : S → EV m} (h : CV F u) (h' : CV F w) : CV F fun y => u y - w y := fun a => cls_sub hF (h a) (h' a)

theorem CV.dot {m : ℕ} {u w : S → EV m} (h : CV F u) (h' : CV F w) : (fun y => u y ⬝ᵥ w y) ∈ F := cls_dot hF h h'

theorem CV.sum {m : ℕ} {ι : Type} [Fintype ι] {u : ι → S → EV m} (h : ∀ i, CV F (u i)) : CV F fun y => ∑ i, u i y := fun a => by
  simp only [Finset.sum_apply]; exact cls_sum hF _ _ fun i _ => h i a

omit hF in
theorem CV.up {n : ℕ} {r : S → ℝ} {u : S → EV n} (h : r ∈ F) (h' : CV F u) : CV F fun y => up (r y) (u y) := fun a => by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [PT4.Jl.up] using h
  · simpa [PT4.Jl.up] using h' j

omit hF in
theorem CV.tail {n : ℕ} {u : S → EV (n + 1)} (h : CV F u) : CV F fun y => Fin.tail (u y) := fun a => h a.succ

theorem CV.zero {m : ℕ} : CV F fun _ : S => (0 : EV m) := fun _ => cls_zero hF

theorem CV.T0 {n : ℕ} {r : S → ℝ} {a c : S → EV n} {u : S → EV (n + 1)} (h1 : r ∈ F) (h2 : CV F a) (h3 : CV F c) (h4 : CV F u) : CV F fun y => T0 (r y) (a y) (c y) (u y) :=
  CV.up (hF.add _ (hF.mul _ h1 _ (h4 0)) _ (h2.dot hF h4.tail)) (h4.tail.add hF (CV.smul hF (h4 0) h3))

theorem CV.Tb {n : ℕ} {r : S → ℝ} {a c : S → EV n} {u : S → EV (n + 1)} (h1 : r ∈ F) (h2 : CV F a) (h3 : CV F c) (h4 : CV F u) : CV F fun y => Tb (r y) (a y) (c y) (u y) := by
  have k := hF.mul _ h1 _ (cls_sub hF (h4 0) (h4.tail.dot hF h3))
  exact CV.up k (h4.tail.sub hF (CV.smul hF k h2))

/-- one large factor for finitely many conditions -/
theorem big {ι : Type} [Finite ι] {a b : S → ι → ℝ} (ha : ∀ i, (fun y => a y i) ∈ F) (hb : ∀ i, (fun y => b y i) ∈ F) (b0 : ∀ y i, 0 < b y i) : ∃ N ∈ F, (∀ y : S, 0 < N y) ∧ ∀ y i, 0 < a y i + N y * b y i := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun y => 1 + ∑ i, (a y i * a y i + 1) * (b y i)⁻¹, hF.add _ (cls_one hF) _ (cls_sum hF _ _ fun i _ => hF.mul _ (hF.add _ (hF.mul _ (ha i) _ (ha i)) _ (cls_one hF)) _ (hF.inv _ (hb i) fun y => (b0 y i).ne')), fun y => ?_, fun y i => ?_⟩
  · have : 0 ≤ ∑ i, (a y i * a y i + 1) * (b y i)⁻¹ := Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (mul_self_nonneg _) zero_le_one) (inv_pos.2 (b0 y i)).le
    show 0 < 1 + _; linarith
  · have h1 : (a y i * a y i + 1) * (b y i)⁻¹ ≤ ∑ i, (a y i * a y i + 1) * (b y i)⁻¹ :=
      Finset.single_le_sum (f := fun i => (a y i * a y i + 1) * (b y i)⁻¹) (fun i _ => mul_nonneg (add_nonneg (mul_self_nonneg _) zero_le_one) (inv_pos.2 (b0 y i)).le) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_right h1 (b0 y i).le
    rw [inv_mul_cancel_right₀ (b0 y i).ne'] at h2
    show 0 < a y i + (1 + ∑ i, (a y i * a y i + 1) * (b y i)⁻¹) * b y i
    nlinarith [b0 y i, sq_nonneg (a y i + 1 / 2)]

/-- LEMMA 5.1(c) -/
theorem Slab.trans {n : ℕ} (hn : 2 ≤ n) {h : S → EV n} (hh : CV F h) {V K V' : Type} {D : S → V → EV n} {C : S → K → EV n} {D' : S → V' → EV n} [Fintype K] (h1 : Slab F h D C) (h2 : Slab F h C D') : Slab F h D D' := by
  classical
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := h1
  obtain ⟨W', Φ', _, _, x', l', Z', d, d', g0, g1, Q'⟩ := h2
  -- the inner vector of the common facet
  let k : S → EV n := fun y => ∑ v, C y v
  have Cr : ∀ v, CV F fun y => C y v := fun v a => by
    have := Q'.fam.xr (d v) a.succ; simp only [Q'.x0] at this; simpa [up] using this
  have kr : CV F k := CV.sum hF Cr
  have hC : ∀ y v, 0 ≤ h y ⬝ᵥ C y v := fun y v => by
    have := (Q.fam.pol y).nn f0 (e' v); rw [Q.l0, Q.x1, up_dot] at this; simpa using this
  have hk : ∀ y, 0 ≤ h y ⬝ᵥ k y := fun y => by rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => hC y v
  have p1 : ∀ y f, f ≠ f1 → 0 < l y f ⬝ᵥ up (h y ⬝ᵥ k y) (k y) := fun y f hf => by
    have e1 : up (h y ⬝ᵥ k y) (k y) = ∑ v, x y (e' v) := by
      simp only [Q.x1, k]
      rw [dotProduct_sum]
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, Finset.sum_apply]
    rw [e1, dotProduct_sum]
    obtain ⟨w, w1, w2⟩ : ∃ w, l y f1 ⬝ᵥ x y w = 0 ∧ l y f ⬝ᵥ x y w ≠ 0 := by
      by_contra q; push Not at q; exact hf (sub_eq (Q.fam.pol y) q)
    obtain ⟨v, rfl⟩ := (Q.z1 w).1 ((Q.fam.tab y f1 w).1 w1)
    exact Finset.sum_pos' (fun v _ => (Q.fam.pol y).nn f _) ⟨v, Finset.mem_univ v, pol_pos (Q.fam.pol y) w2⟩
  have p2 : ∀ y f, f ≠ g0 → 0 < l' y f ⬝ᵥ up 0 (k y) := fun y f hf => by
    have e1 : up 0 (k y) = ∑ v, x' y (d v) := by
      simp only [Q'.x0, k]
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, Finset.sum_apply]
    rw [e1, dotProduct_sum]
    obtain ⟨w, w1, w2⟩ : ∃ w, l' y g0 ⬝ᵥ x' y w = 0 ∧ l' y f ⬝ᵥ x' y w ≠ 0 := by
      by_contra q; push Not at q; exact hf (sub_eq (Q'.fam.pol y) q)
    obtain ⟨v, rfl⟩ := (Q'.z0 w).1 ((Q'.fam.tab y g0 w).1 w1)
    exact Finset.sum_pos' (fun v _ => (Q'.fam.pol y).nn f _) ⟨v, Finset.mem_univ v, pol_pos (Q'.fam.pol y) w2⟩
  -- the heights over the two ends
  have s1 : ∀ y w, ¬ Z' g0 w → 0 < x' y w 0 := fun y w hw => by
    have := pol_pos (Q'.fam.pol y) (f := g0) (v := w) fun q => hw ((Q'.fam.tab y _ _).1 q)
    rw [Q'.l0, ← up_eta (x' y w), up_dot] at this; simpa using this
  have s2 : ∀ y w, ¬ Z f1 w → 0 < h y ⬝ᵥ Fin.tail (x y w) - x y w 0 := fun y w hw => by
    have := pol_pos (Q.fam.pol y) (f := f1) (v := w) fun q => hw ((Q.fam.tab y _ _).1 q)
    rw [Q.l1, ← up_eta (x y w), up_dot] at this
    linarith
  -- the factor N
  obtain ⟨N, NF, N0, hN⟩ := big hF (ι := {p : Φ × W' // p.1 ≠ f1 ∧ ¬ Z' g0 p.2} ⊕ {p : Φ' × W // p.1 ≠ g0 ∧ ¬ Z f1 p.2})
    (a := fun y => Sum.elim (fun p => l y p.1.1 ⬝ᵥ up (h y ⬝ᵥ Fin.tail (x' y p.1.2) + x' y p.1.2 0) (Fin.tail (x' y p.1.2)))
      fun p => l' y p.1.1 ⬝ᵥ up (x y p.1.2 0 - h y ⬝ᵥ Fin.tail (x y p.1.2)) (Fin.tail (x y p.1.2)))
    (b := fun y => Sum.elim (fun p => x' y p.1.2 0 * (l y p.1.1 ⬝ᵥ up (h y ⬝ᵥ k y) (k y)))
      fun p => (h y ⬝ᵥ Fin.tail (x y p.1.2) - x y p.1.2 0) * (l' y p.1.1 ⬝ᵥ up 0 (k y)))
    (by
      rintro (p | p)
      · exact (Q.fam.lr _).dot hF (CV.up (hF.add _ (hh.dot hF (Q'.fam.xr _).tail) _ (Q'.fam.xr _ 0)) (Q'.fam.xr _).tail)
      · exact (Q'.fam.lr _).dot hF (CV.up (cls_sub hF (Q.fam.xr _ 0) (hh.dot hF (Q.fam.xr _).tail)) (Q.fam.xr _).tail))
    (by
      rintro (p | p)
      · exact hF.mul _ (Q'.fam.xr _ 0) _ ((Q.fam.lr _).dot hF (CV.up (hh.dot hF kr) kr))
      · exact hF.mul _ (cls_sub hF (hh.dot hF (Q.fam.xr _).tail) (Q.fam.xr _ 0)) _ ((Q'.fam.lr _).dot hF (CV.up (cls_zero hF) kr)))
    (by
      rintro y (p | p)
      · exact mul_pos (s1 y _ p.2.2) (p1 y _ p.2.1)
      · exact mul_pos (s2 y _ p.2.2) (p2 y _ p.2.1))
  -- the maps
  let c : S → EV n := fun y => N y • k y
  let r : S → ℝ := fun y => N y * (h y ⬝ᵥ k y) + 1
  have cr : CV F c := CV.smul hF NF kr
  have rr : r ∈ F := hF.add _ (hF.mul _ NF _ (hh.dot hF kr)) _ (cls_one hF)
  have r0 : ∀ y, 0 < r y := fun y => by have := mul_nonneg (N0 y).le (hk y); show 0 < _ + 1; linarith
  have hc : ∀ y, h y ⬝ᵥ c y = r y - 1 := fun y => by simp only [c, r, dotProduct_smul, smul_eq_mul]; ring
  have hL : ∀ y, 1 * (r y - h y ⬝ᵥ c y) = 1 := fun y => by rw [hc]; ring
  let ρ : S → ℝ := fun y => (1 + r y)⁻¹
  have ρ0 : ∀ y, 0 < ρ y := fun y => inv_pos.2 (by linarith [r0 y])
  have ρr : ρ ∈ F := hF.inv _ (hF.add _ (cls_one hF) _ rr) fun y => by linarith [r0 y]
  let t : S → EV n := fun y => (-ρ y) • c y
  have tr : CV F t := CV.smul hF (cls_neg hF ρr) cr
  have hM : ∀ y, (1 + r y) * (ρ y - (0 : EV n) ⬝ᵥ t y) = 1 := fun y => by
    rw [zero_dotProduct, sub_zero]; exact mul_inv_cancel₀ (by linarith [r0 y])
  -- the second slab, moved
  let u' : S → W' → EV (n + 1) := fun y w => T0 (r y) (h y) (c y) (x' y w)
  let m' : S → Φ' → EV (n + 1) := fun y f => Tb 1 (h y) (c y) (l' y f)
  have P' : ∀ y, Pol (u' y) (m' y) := fun y => pol_lin (Q'.fam.pol y) (Te (r y) 1 (h y) (c y) (hL y)) (Tb 1 (h y) (c y)) (Tb_dot (hL y))
  have m0 : ∀ y, m' y g0 = -((1 : ℝ) • l y f1) := fun y => by
    simp only [m', Q'.l0, Q.l1]
    rw [Tb_up, zero_dotProduct, one_smul, ← neg_one_smul ℝ (up (-1) (h y)), up_smul]; simp
  have uK : ∀ y v, u' y (d v) = x y (e' v) := fun y v => by simp only [u', Q'.x0, Q.x1]; rw [T0_up]; simp
  have tb' : ∀ y f w, m' y f ⬝ᵥ u' y w = l' y f ⬝ᵥ x' y w := fun y f w => Tb_dot (hL y) _ _
  have ms : ∀ y f (w : W), m' y f ⬝ᵥ x y w = l' y f ⬝ᵥ up (x y w 0 - h y ⬝ᵥ Fin.tail (x y w)) (Fin.tail (x y w)) + N y * ((h y ⬝ᵥ Fin.tail (x y w) - x y w 0) * (l' y f ⬝ᵥ up 0 (k y))) := fun y f w => by
    have : x y w = Te (r y) 1 (h y) (c y) (hL y) (up (x y w 0 - h y ⬝ᵥ Fin.tail (x y w)) (Fin.tail (x y w)) + (N y * (h y ⬝ᵥ Fin.tail (x y w) - x y w 0)) • up 0 (k y)) := by
      show _ = T0 _ _ _ _
      rw [up_smul, up_add, T0_up]
      conv_lhs => rw [← up_eta (x y w)]
      congr 1
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; simp only [r]; ring
      · simp only [c, smul_smul]; rw [add_assoc, ← add_smul]; ring_nf; simp
    conv_lhs => rw [this]
    rw [Tb_dot, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have G : ∀ y, Pol (gx (x y) (u' y) (m' y) g0) (gl (l y) (m' y) f1 g0) := fun y => by
    refine glue_pol2 (Q.fam.pol y) (P' y) (r := 1) one_pos (m0 y) (fun v hv => ?_) (fun v' hv' => ?_) (fun f hf w hw => ?_) (fun f hf w hw => ?_) (by omega)
    · obtain ⟨a, rfl⟩ := (Q.z1 v).1 ((Q.fam.tab y _ _).1 hv)
      refine ⟨d a, 1, one_pos, ?_, by rw [one_smul, uK]⟩
      rw [tb']; exact (Q'.fam.tab y _ _).2 ((Q'.z0 _).2 ⟨a, rfl⟩)
    · rw [tb'] at hv'
      obtain ⟨a, rfl⟩ := (Q'.z0 v').1 ((Q'.fam.tab y _ _).1 hv')
      exact ⟨e' a, 1, one_pos, (Q.fam.tab y _ _).2 ((Q.z1 _).2 ⟨a, rfl⟩), by rw [one_smul, uK]⟩
    · rw [tb'] at hw
      have := hN y (.inl ⟨(f, w), hf, fun q => hw ((Q'.fam.tab y _ _).2 q)⟩)
      simp only [Sum.elim_inl] at this
      have q : u' y w = up (h y ⬝ᵥ Fin.tail (x' y w) + x' y w 0) (Fin.tail (x' y w)) + (N y * x' y w 0) • up (h y ⬝ᵥ k y) (k y) := by
        simp only [u', T0]
        rw [up_smul, up_add]
        congr 1
        · simp only [r]; ring
        · simp only [c, smul_smul]; rw [mul_comm]
      rw [q, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc]; exact this
    · rw [ms]
      have := hN y (.inr ⟨(f, w), hf, fun q => hw ((Q.fam.tab y _ _).2 q)⟩)
      exact this
  -- the names
  let eW : ∀ y, W ⊕ {w // ¬ Z' g0 w} ≃ W ⊕ {w // m' y g0 ⬝ᵥ u' y w ≠ 0} := fun y => Equiv.sumCongr (Equiv.refl W) (Equiv.subtypeEquivRight fun w => by rw [tb']; exact not_congr (Q'.fam.tab y _ _).symm)
  let X : S → W ⊕ {w // ¬ Z' g0 w} → EV (n + 1) := fun y => Sum.elim (x y) fun w => u' y w.1
  let L : S → {f // f ≠ f1} ⊕ {f // f ≠ g0} → EV (n + 1) := fun y => Sum.elim (fun f => l y f.1) fun f => m' y f.1
  have G2 : ∀ y, Pol (X y) (L y) := fun y => by
    have := pol_reix (G y) (eW y) (Equiv.refl _)
    convert this using 1
    · funext w; rcases w with w | w <;> rfl
    · funext w; rcases w with w | w <;> rfl
  have G3 : ∀ y, Pol (fun w => T0 (ρ y) 0 (t y) (X y w)) (fun f => ρ y • Tb (1 + r y) 0 (t y) (L y f)) := fun y => by
    have := pol_scale (pol_lin (G2 y) (Te (ρ y) (1 + r y) 0 (t y) (hM y)) (Tb (1 + r y) 0 (t y)) (Tb_dot (hM y))) (k := fun _ => 1) (a := fun _ => ρ y) (fun _ => one_pos) fun _ => ρ0 y
    convert this using 1
    funext w; rw [one_smul]; rfl
  have G4 : ∀ y f w, (ρ y • Tb (1 + r y) 0 (t y) (L y f)) ⬝ᵥ T0 (ρ y) 0 (t y) (X y w) = ρ y * (L y f ⬝ᵥ X y w) := fun y f w => by
    rw [smul_dotProduct, smul_eq_mul]; congr 1; exact Tb_dot (hM y) _ _
  have dj' : ∀ v, ¬ Z f1 (e v) := fun v q => by
    obtain ⟨u, hu⟩ := (Q.z1 _).1 q
    exact Q.dj u (hu ▸ (Q.z0 _).2 ⟨v, rfl⟩)
  have ρi : ∀ y, ρ y * (1 + r y) = 1 := fun y => inv_mul_cancel₀ (by linarith [r0 y])
  refine ⟨_, _, inferInstance, inferInstance, fun y w => T0 (ρ y) 0 (t y) (X y w), fun y f => ρ y • Tb (1 + r y) 0 (t y) (L y f),
    fun f w => Sum.elim (fun f => Sum.elim (fun w => Z f.1 w) (fun _ => False) w) (fun f => Sum.elim (fun w => ∃ v, w = e' v ∧ Z' f.1 (d v)) (fun w => Z' f.1 w.1) w) f,
    fun v => .inl (e v), fun v => .inr ⟨d' v, Q'.dj v⟩, .inl ⟨f0, Q.ne⟩, .inr ⟨g1, Q'.ne.symm⟩, ⟨G3, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, by simp, fun v q => q, fun a b q => Q.i0 (Sum.inl.inj q), fun a b q => Q'.i1 (congrArg Subtype.val (Sum.inr.inj q))⟩
  · intro y f w
    rw [G4, mul_eq_zero, or_iff_right (ρ0 y).ne']
    rcases f with f | f <;> rcases w with w | w
    · exact Q.fam.tab y _ _
    · refine iff_of_false (ne_of_gt ?_) not_false
      have := hN y (.inl ⟨(f.1, w.1), f.2, w.2⟩)
      simp only [Sum.elim_inl] at this
      have q : u' y w = up (h y ⬝ᵥ Fin.tail (x' y w) + x' y w 0) (Fin.tail (x' y w)) + (N y * x' y w 0) • up (h y ⬝ᵥ k y) (k y) := by
        simp only [u', T0]
        rw [up_smul, up_add]
        congr 1
        · simp only [r]; ring
        · simp only [c, smul_smul]; rw [mul_comm]
      show 0 < l y f.1 ⬝ᵥ u' y w.1
      rw [q, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc]; exact this
    · show m' y f.1 ⬝ᵥ x y w = 0 ↔ ∃ v, w = e' v ∧ Z' f.1 (d v)
      by_cases q : Z f1 w
      · obtain ⟨a, rfl⟩ := (Q.z1 w).1 q
        rw [← uK, tb', Q'.fam.tab]
        refine ⟨fun q => ⟨a, rfl, q⟩, ?_⟩
        rintro ⟨b, b1, b2⟩
        have : d a = d b := by
          refine (Q'.fam.pol y).iv (d b) (d a) 1 ?_
          rw [one_smul, Q'.x0, Q'.x0]
          have := congrArg (x y) b1
          rw [Q.x1, Q.x1] at this
          rw [(up_inj this).2]
        rw [this]; exact b2
      · refine iff_of_false (ne_of_gt ?_) fun ⟨a, a1, _⟩ => q ((Q.z1 _).2 ⟨a, a1⟩)
        rw [ms]; exact hN y (.inr ⟨(f.1, w), f.2, q⟩)
    · show m' y f.1 ⬝ᵥ u' y w.1 = 0 ↔ Z' f.1 w.1
      rw [tb']; exact Q'.fam.tab y _ _
  · rintro (w | w)
    · exact CV.T0 hF ρr (CV.zero hF) tr (Q.fam.xr w)
    · exact CV.T0 hF ρr (CV.zero hF) tr (CV.T0 hF rr hh cr (Q'.fam.xr w.1))
  · have q := hF.add _ (cls_one hF) _ rr
    rintro (f | f)
    · exact CV.smul hF ρr (CV.Tb hF q (CV.zero hF) tr (Q.fam.lr f.1))
    · exact CV.smul hF ρr (CV.Tb hF q (CV.zero hF) tr (CV.Tb hF (cls_one hF) hh cr (Q'.fam.lr f.1)))
  · intro y v
    show T0 (ρ y) 0 (t y) (x y (e v)) = _
    rw [Q.x0, T0_up]; simp
  · intro y v
    show T0 (ρ y) 0 (t y) (T0 (r y) (h y) (c y) (x' y (d' v))) = _
    rw [Q'.x1, T0_up, T0_up]
    have a : r y * (h y ⬝ᵥ D' y v) + h y ⬝ᵥ D' y v = (1 + r y) * (h y ⬝ᵥ D' y v) := by ring
    congr 1
    · rw [zero_dotProduct, add_zero, a, ← mul_assoc, ρi, one_mul]
    · rw [a]; simp only [t, smul_smul]
      have : (1 + r y) * (h y ⬝ᵥ D' y v) * -ρ y = -(h y ⬝ᵥ D' y v) := by linear_combination -(h y ⬝ᵥ D' y v) * ρi y
      rw [this, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · intro y
    show ρ y • Tb (1 + r y) 0 (t y) (l y f0) = _
    rw [Q.l0, Tb_up, up_smul]
    congr 1
    · rw [zero_dotProduct, sub_zero, mul_one, ρi]
    · simp
  · intro y
    show ρ y • Tb (1 + r y) 0 (t y) (Tb 1 (h y) (c y) (l' y g1)) = _
    rw [Q'.l1, Tb_up, Tb_up, up_smul]
    have a : 1 * (-1 - h y ⬝ᵥ c y) = -r y := by rw [hc]; ring
    have b : h y - (-r y) • h y = (1 + r y) • h y := sbb _ _
    rw [a, b]
    congr 1
    · simp only [t, smul_dotProduct, dotProduct_smul, smul_eq_mul]; rw [hc]
      have := ρi y
      linear_combination (-(r y) + (1 + r y) * (r y - 1) * ρ y + (r y - 1)) * this
    · rw [smul_zero, sub_zero, smul_smul, ρi, one_smul]
  · rintro (w | w)
    · show Z f0 w ↔ _
      rw [Q.z0]; simp
    · show False ↔ _
      simp
  · rintro (w | w)
    · show (∃ v, w = e' v ∧ Z' g1 (d v)) ↔ _
      refine ⟨fun ⟨v, _, q⟩ => ?_, fun ⟨v, q⟩ => by simp at q⟩
      obtain ⟨u, hu⟩ := (Q'.z1 _).1 q
      exact absurd ((Q'.z0 _).2 ⟨v, rfl⟩) (hu ▸ Q'.dj u)
    · show Z' g1 w.1 ↔ _
      rw [Q'.z1]
      exact ⟨fun ⟨v, q⟩ => ⟨v, congrArg _ (Subtype.ext q)⟩, fun ⟨v, q⟩ => ⟨v, congrArg Subtype.val (Sum.inr.inj q)⟩⟩

/-- LEMMA 5.1(b) -/
theorem Slab.symm {n : ℕ} {h : S → EV n} (hh : CV F h) {V V' : Type} {D : S → V → EV n} {D' : S → V' → EV n} (h1 : Slab F h D D') : Slab F h D' D := by
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := h1
  have k : ∀ y, (-1 : ℝ) * (-1 - h y ⬝ᵥ (0 : EV n)) = 1 := fun y => by rw [dotProduct_zero]; ring
  have m1 : (fun _ : S => (-1 : ℝ)) ∈ F := by simpa using cls_nat hF (-1)
  refine ⟨W, Φ, _, _, fun y w => T0 (-1) (h y) 0 (x y w), fun y f => Tb (-1) (h y) 0 (l y f), Z, e', e, f1, f0,
    ⟨fun y => pol_lin (Q.fam.pol y) (Te (-1) (-1) (h y) 0 (k y)) _ (Tb_dot (k y)), fun y f w => ?_, fun w => CV.T0 hF m1 hh (CV.zero hF) (Q.fam.xr w), fun f => CV.Tb hF m1 hh (CV.zero hF) (Q.fam.lr f)⟩,
    fun y v => ?_, fun y v => ?_, fun y => ?_, fun y => ?_, Q.z1, Q.z0, Q.ne.symm, fun v q => ?_, Q.i1, Q.i0⟩
  · rw [← Q.fam.tab y]; exact iff_of_eq (congrArg (· = 0) (Tb_dot (k y) _ _))
  · rw [Q.x1, T0_up]; congr 1
    · ring
    · rw [smul_zero, add_zero]
  · rw [Q.x0, T0_up]; congr 1
    · ring
    · rw [smul_zero, add_zero]
  · rw [Q.l1, Tb_up]; simp
  · rw [Q.l0, Tb_up]; simp
  · obtain ⟨u, hu⟩ := (Q.z1 _).1 q
    exact Q.dj u (hu ▸ (Q.z0 _).2 ⟨v, rfl⟩)

/-- positive factors and new names at the second end -/
theorem Slab.rel {n : ℕ} {h : S → EV n} {V V' U : Type} {D : S → V → EV n} {D' : S → V' → EV n} (h1 : Slab F h D D') (σ : U ≃ V') {k : S → U → ℝ} (kr : ∀ u, (fun y => k y u) ∈ F) (k0 : ∀ y u, 0 < k y u) {D'' : S → U → EV n}
    (hD : ∀ y u, D'' y u = k y u • D' y (σ u)) : Slab F h D D'' := by
  classical
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := h1
  let t : S → W → ℝ := fun y w => if q : ∃ v, w = e' v then k y (σ.symm q.choose) else 1
  have te : ∀ y u, t y (e' (σ u)) = k y u := fun y u => by
    have q : ∃ v, e' (σ u) = e' v := ⟨_, rfl⟩
    simp only [t, dif_pos q]
    rw [← Q.i1 q.choose_spec, σ.symm_apply_apply]
  have t1 : ∀ y v, t y (e v) = 1 := fun y v => by
    refine dif_neg fun ⟨u, hu⟩ => Q.dj u (hu ▸ (Q.z0 _).2 ⟨v, rfl⟩)
  have t0 : ∀ y w, 0 < t y w := fun y w => by simp only [t]; split_ifs; exacts [k0 y _, one_pos]
  refine ⟨W, Φ, _, _, fun y w => t y w • x y w, l, Z, e, fun u => e' (σ u), f0, f1, ⟨fun y => ?_, fun y f w => ?_, fun w => CV.smul hF ?_ (Q.fam.xr w), Q.fam.lr⟩, fun y v => ?_, fun y u => ?_, Q.l0, Q.l1, Q.z0, fun w => ?_, Q.ne, fun u => Q.dj _, Q.i0, Q.i1.comp σ.injective⟩
  · have := pol_scale (Q.fam.pol y) (t0 y) (a := fun _ => 1) fun _ => one_pos
    simpa using this
  · rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right (t0 y w).ne']; exact Q.fam.tab y f w
  · by_cases q : ∃ v, w = e' v
    · simp only [t, dif_pos q]; exact kr _
    · simp only [t, dif_neg q]; exact cls_one hF
  · show t y (e v) • x y (e v) = _
    rw [t1, one_smul]; exact Q.x0 y v
  · show t y (e' (σ u)) • x y (e' (σ u)) = _
    rw [te, Q.x1, up_smul, hD, dotProduct_smul]; rfl
  · rw [Q.z1]; exact ⟨fun ⟨v, q⟩ => ⟨σ.symm v, by rw [σ.apply_symm_apply]; exact q⟩, fun ⟨v, q⟩ => ⟨_, q⟩⟩

omit hF in
theorem Fam.reix {m : ℕ} {W Φ W' Φ' : Type} [Fintype W] [Fintype Φ] [Fintype W'] [Fintype Φ'] {x : S → W → EV m} {l : S → Φ → EV m} {Z : Φ → W → Prop} (P : Fam F x l Z) (e : W' ≃ W) (e' : Φ' ≃ Φ) :
    Fam F (fun y w => x y (e w)) (fun y f => l y (e' f)) fun f w => Z (e' f) (e w) :=
  ⟨fun y => pol_reix (P.pol y) e e', fun y f w => P.tab y _ _, fun w => P.xr _, fun f => P.lr _⟩

end slab

end PT4.Jl

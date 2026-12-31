/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorCompact.Three

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

A folded prism over the points q_j with a form m >= 0 has the points (q_j, m(q_j)) and (q_j, -m(q_j)). Its facets are the two caps, given by m - t >= 0 and m + t >= 0, and sides over facets of the base (Fold.facets). A matrix S is called unique for the rank n if each matrix of rank at most n with the same zeros and signs is S up to positive factors of the rows and of the columns. This property and the property of having an escaping path do not change when rows get positive factors or when the matrix is transposed.
Fold.lift. Let a path of matrices for the base together with a path of the height form be given, such that the zeros and signs stay the same before the end. The values of the forms of the prism are sums of values of the base and of the height form, so they give a path for the prism, with rank at most 5. of_slide uses a slide of the base and of_move a move of the height form alone.
uniqA and uniqB. With seven facets in dimension 5 there are two relations between the forms. Five rows with the given zeros fix all quotients of the coefficients, and the positive factors of the columns take up the rest. So all matrices with these zeros and signs agree up to positive factors.
values and cls. With one facet more than a simplex there is exactly one relation between the forms. The values at a point are the solutions of this relation. A vertex misses exactly one facet with the coefficient 0, or two facets whose coefficients have different signs.

=== STATEMENTS
* Fold.lift : An escaping path of the matrix of the base together with its height form gives an escaping path of rank 5 for the folded prism.
* Fold.of_slide : A slide of the base gives an escaping path of rank 5 for the folded prism.
* Fold.of_move : A move of the height form alone that ends at a new zero gives an escaping path of rank 5 for the folded prism.
* Fold.facets : Each facet of the folded prism is one of the two caps or a side over a facet of the base.
* Fold.card_le : The folded prism has at most two facets more than the base.
* Cfg.uniqA : In dimension 5 with seven facets, five rows with the zeros of the first explicit table make the matrix unique.
* Cfg.uniqB : In dimension 5 with seven facets, five rows with the zeros of the second explicit table make the matrix unique.
-/

/-! # Mirror compact: lift

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.M4

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

open PT4Fin (Eh hom)

/-! ## 1. Change of coordinates, scaling, uniqueness -/
/-- each matrix of rank ≤ n with the zeros and signs of S is S up to positive factors of the rows and columns -/
def Uniq {ι κ : Type} (n : ℕ) (S : ι → κ → ℝ) : Prop :=
  ∀ S' : ι → κ → ℝ, Rk n S' → Same S S' → ∃ (a : ι → ℝ) (b : κ → ℝ), (∀ i, 0 < a i) ∧ (∀ k, 0 < b k) ∧ ∀ i k, S' i k = a i * b k * S i k

theorem Uniq.swap {ι κ : Type} {n : ℕ} {S : ι → κ → ℝ} (h : Uniq n S) : Uniq n fun k i => S i k := by
  intro S' h1 h2
  obtain ⟨a, b, a0, b0, h3⟩ := h (fun i k => S' k i) h1.swap fun i k => h2 k i
  exact ⟨b, a, b0, a0, fun k i => (h3 i k).trans (by ring)⟩

theorem Uniq.scale {ι κ : Type} {n : ℕ} {S S₁ : ι → κ → ℝ} (h : Uniq n S) (c : ι → ℝ) (hc : ∀ i, 0 < c i) (e : ∀ i k, S₁ i k = c i * S i k) : Uniq n S₁ := by
  intro S' h1 h2
  obtain ⟨a, b, a0, b0, h3⟩ := h S' h1 fun i k => ⟨fun q => (h2 i k).1 (by rw [e, q, mul_zero]), fun q => (h2 i k).2 (by rw [e]; exact mul_ne_zero (hc i).ne' q)⟩
  exact ⟨fun i => a i / c i, b, fun i => div_pos (a0 i) (hc i), b0, fun i k => by rw [h3, e]; have := (hc i).ne'; field_simp⟩

theorem Esc.scale {ι κ : Type} {n : ℕ} {S S₁ : ι → κ → ℝ} (h : Esc n S) (c : ι → ℝ) (hc : ∀ i, 0 < c i) (e : ∀ i k, S₁ i k = c i * S i k) : Esc n S₁ := by
  obtain ⟨T, M, h0, h1, h2, h3, p, x, A, s, h4, h5, h6, h7⟩ := h
  have e0 : ∀ i k, S₁ i k = 0 ↔ S i k = 0 := fun i k => by rw [e, mul_eq_zero, or_iff_right (hc i).ne']
  refine ⟨T, fun t i k => c i * M t i k, h0, fun i k => continuous_const.mul (h1 i k), fun i k => by show c i * M 0 i k = _; rw [h2, e], fun t a b => ⟨?_, fun i k => ⟨fun q => ?_, fun q => ?_⟩⟩, p, x, A, s, fun j q => h4 j ((e0 _ _).1 q), fun j q => h5 j ((e0 _ _).1 q), ?_, ?_⟩
  · obtain ⟨X, Y, hX⟩ := (h3 t a b).1
    exact ⟨fun i => c i • X i, Y, fun i k => by rw [smul_dotProduct, ← hX]; rfl⟩
  · show c i * M t i k = 0
    rw [((h3 t a b).2 i k).1 ((e0 _ _).1 q), mul_zero]
  · exact mul_pos (hc i) (((h3 t a b).2 i k).2 fun q' => q ((e0 _ _).2 q'))
  · rw [Finset.prod_mul_distrib, h6, mul_zero]
  · rw [Finset.prod_mul_distrib]; exact mul_ne_zero (Finset.prod_pos fun j _ => hc _).ne' h7

section

variable {ι κ E E' : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- a linear bijection and positive factors of the vertices carry a configuration to a configuration -/
theorem Cfg.map {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (A : E ≃ₗ[ℝ] E') (c : ι → ℝ) (x' : ι → E') (hc : ∀ i, 0 < c i) (hx : ∀ i, A (x i) = c i • x' i) :
    Cfg x' (fun k => (y k).comp A.symm.toLinearMap) ∧ ∀ i k, y k (x i) = c i * (y k).comp A.symm.toLinearMap (x' i) := by
  have hx2 : ∀ i, A.symm (x' i) = (c i)⁻¹ • x i := fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul, hx, smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul]
  have v1 : ∀ i (f : Dual ℝ E), f.comp A.symm.toLinearMap (x' i) = (c i)⁻¹ * f (x i) := fun i f => by
    show f (A.symm (x' i)) = _; rw [hx2, map_smul, smul_eq_mul]
  have v2 : ∀ i (f : Dual ℝ E), f.comp A.symm.toLinearMap (x' i) = 0 ↔ f (x i) = 0 := fun i f => by
    rw [v1, mul_eq_zero, or_iff_right (inv_ne_zero (hc i).ne')]
  have v3 : ∀ i (f : Dual ℝ E'), f.comp A.toLinearMap (x i) = c i * f (x' i) := fun i f => by
    show f (A (x i)) = _; rw [hx, map_smul, smul_eq_mul]
  have v4 : ∀ i (f : Dual ℝ E'), f.comp A.toLinearMap (x i) = 0 ↔ f (x' i) = 0 := fun i f => by
    rw [v3, mul_eq_zero, or_iff_right (hc i).ne']
  have back : ∀ f : Dual ℝ E', f = (f.comp A.toLinearMap).comp A.symm.toLinearMap := fun f => LinearMap.ext fun z => by simp
  have hs : ∀ f : Dual ℝ E, f.comp A.symm.toLinearMap = 0 → f = 0 := fun f h => LinearMap.ext fun z => by
    have := LinearMap.congr_fun h (A z); simpa using this
  refine ⟨⟨fun i k => ?_, fun k h => C.ne k (hs _ h), fun i h => ?_, ?_, ?_, fun f hf => ?_, fun z hz => ?_, fun k l h => ?_, fun i j h => ?_, fun k f hf => ?_, fun i z hz => ?_⟩, fun i k => ?_⟩
  · rw [v1]; exact mul_nonneg (inv_pos.2 (hc i)).le (C.nn i k)
  · have := hx i; rw [h, smul_zero] at this; exact C.ned i (A.map_eq_zero_iff.1 this)
  · rw [eq_top_iff]
    intro z _
    have h1 : A.symm z ∈ Submodule.span ℝ (Set.range x) := by rw [C.span]; trivial
    have h2 : A (A.symm z) ∈ (Submodule.span ℝ (Set.range x)).map A.toLinearMap := Submodule.mem_map_of_mem h1
    rw [A.apply_symm_apply, Submodule.map_span] at h2
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show A (x i) ∈ _
    rw [hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [eq_top_iff]
    intro f _
    have h1 : f.comp A.toLinearMap ∈ Submodule.span ℝ (Set.range y) := by rw [C.spand]; trivial
    have h2 := Submodule.mem_map_of_mem (f := LinearMap.lcomp ℝ ℝ A.symm.toLinearMap) h1
    rw [Submodule.map_span] at h2
    have e : LinearMap.lcomp ℝ ℝ A.symm.toLinearMap (f.comp A.toLinearMap) = f := (back f).symm
    rw [e] at h2
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨k, rfl⟩
  · obtain ⟨a, a0, ha⟩ := C.gen (f.comp A.toLinearMap) fun i => by rw [v3]; exact mul_nonneg (hc i).le (hf i)
    refine ⟨a, a0, ?_⟩
    rw [back f, ha]
    ext z; simp
  · obtain ⟨a, a0, ha⟩ := C.gend (A.symm z) fun k => hz k
    refine ⟨fun i => a i * c i, fun i => mul_nonneg (a0 i) (hc i).le, ?_⟩
    have := congrArg A ha
    rw [A.apply_symm_apply, map_sum] at this
    rw [this]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hx, smul_smul]
  · exact C.irr k l fun i hi => (v2 i _).1 (h i ((v2 i _).2 hi))
  · exact C.irrd i j fun k hk => (v2 j _).1 (h k ((v2 i _).2 hk))
  · obtain ⟨a, ha⟩ := C.rk k (f.comp A.toLinearMap) fun i hi => (v4 i f).2 (hf i ((v2 i _).2 hi))
    exact ⟨a, by rw [back f, ha]; ext z; simp⟩
  · obtain ⟨a, ha⟩ := C.rkd i (A.symm z) fun k hk => hz k ((v2 i _).2 hk)
    refine ⟨a * c i, ?_⟩
    rw [mul_smul, ← hx, ← map_smul, ← ha, A.apply_symm_apply]
  · rw [v1, mul_inv_cancel_left₀ (hc i).ne']

/-- a homogeneous 3-polytope with its facets -/
theorem cfg_hp {J F : Type} [Fintype J] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (hd : finrank ℝ F = 4) (q : J → F) (hq : PT4.Pu3.HP q) :
    ∃ (L : Type) (_ : Fintype L) (h : L → Dual ℝ F), Cfg q h ∧ incs q h + 4 ≤ 2 * (Fintype.card J + Fintype.card L) := by
  classical
  obtain ⟨A, c, v, hv, hA⟩ := PT4.Pu3.chart (d := 3) hd q hq
  obtain ⟨y, C, hy⟩ := cfg_of hv (PT4.G.base hv)
  have h1 := incs_le hv (PT4.G.base hv) y hy
  obtain ⟨C', hC'⟩ := C.map A.symm (fun i => (c i)⁻¹) q (fun i => inv_pos.2 (hA i).1) fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul, (hA i).2, smul_smul, inv_mul_cancel₀ (hA i).1.ne', one_smul]; rfl
  refine ⟨PT4.GConv.Fac v, inferInstance, _, C', ?_⟩
  convert h1 using 2
  unfold incs
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hC', mul_eq_zero, or_iff_right (inv_ne_zero (hA p.1).1.ne')]

end

end PT4.M4

open Module

set_option linter.unusedSectionVars false

namespace PT4.M4

section

variable {ι κ J L F : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype L] [AddCommGroup F] [Module ℝ F]

/-- the folded prism: over each point q_j of the base there are the points (q_j, m(q_j)) and (q_j, -m(q_j)) -/
structure Fold (x : ι → F × ℝ) (q : J → F) (m : Dual ℝ F) (r : ι → J) (ε : ι → ℝ) : Prop where
  sg : ∀ i, ε i = 1 ∨ ε i = -1
  eq : ∀ i, x i = (q (r i), ε i * m (q (r i)))
  nn : ∀ j, 0 ≤ m (q j)
  m0 : m ≠ 0
  ex : ∀ j, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ i, r i = j ∧ (ε i = σ ∨ m (q j) = 0)

/-- the slack matrix of the base with one more column (none) for the height form m -/
def hat (q : J → F) (h : L → Dual ℝ F) (m : Dual ℝ F) (j : J) : Option L → ℝ
  | none => m (q j)
  | some R => h R (q j)

theorem Cfg.sub {E : Type} [AddCommGroup E] [Module ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (g : Dual ℝ E) (h : ∀ i, 0 ≤ g (x i)) (g0 : g ≠ 0) :
    ∃ k, ∀ i, g (x i) = 0 → y k (x i) = 0 := by
  obtain ⟨a, a0, ha⟩ := C.gen g h
  have : ∃ k, a k ≠ 0 := by
    by_contra q
    push Not at q
    exact g0 (by rw [ha]; exact Finset.sum_eq_zero fun k _ => by rw [q, zero_smul])
  obtain ⟨k, hk⟩ := this
  refine ⟨k, fun i hi => ?_⟩
  rw [ha, LinearMap.sum_apply] at hi
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (a0 k) (C.nn i k)).1 (by simpa using hi) k (Finset.mem_univ _)
  exact (mul_eq_zero.1 this).resolve_left hk

theorem Cfg.zero {E : Type} [AddCommGroup E] [Module ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (f g : Dual ℝ E) (h : ∀ i, f (x i) = g (x i)) : f = g := by
  refine LinearMap.ext_on_range (v := x) C.span h

variable {x : ι → F × ℝ} {y : κ → Dual ℝ (F × ℝ)} {q : J → F} {h : L → Dual ℝ F} {m : Dual ℝ F} {r : ι → J} {ε : ι → ℝ}

theorem split (f : Dual ℝ (F × ℝ)) (z : F) (t : ℝ) : f (z, t) = f (z, 0) + t * f (0, 1) := by
  have : (z, t) = (z, (0:ℝ)) + t • ((0:F), (1:ℝ)) := by simp
  rw [this, map_add, map_smul, smul_eq_mul]

theorem Fold.val (P : Fold x q m r ε) (f : Dual ℝ (F × ℝ)) (i : ι) : f (x i) = f (q (r i), 0) + ε i * m (q (r i)) * f (0, 1) := by
  rw [P.eq, split]

/-- a form that is ≥ 0 on the folded prism is a form of the base plus a multiple of a cap -/
theorem Fold.form (P : Fold x q m r ε) (B : Cfg q h) (f : Dual ℝ (F × ℝ)) (hf : ∀ i, 0 ≤ f (x i)) :
    ∃ a : L → ℝ, (∀ R, 0 ≤ a R) ∧ ∀ z, f (z, 0) = ∑ R, a R * h R z + |f (0, 1)| * m z := by
  obtain ⟨a, a0, ha⟩ := B.gen (f.comp (LinearMap.inl ℝ F ℝ) - |f (0, 1)| • m) fun j => by
    show 0 ≤ f (q j, 0) - |f (0, 1)| * m (q j)
    rcases le_total 0 (f (0, 1)) with c | c
    · obtain ⟨i, rfl, hi⟩ := P.ex j (-1) (Or.inr rfl)
      have := hf i
      rw [P.val] at this
      rw [abs_of_nonneg c]
      rcases hi with hi | hi
      · rw [hi] at this; linarith
      · rw [hi] at this ⊢; linarith
    · obtain ⟨i, rfl, hi⟩ := P.ex j 1 (Or.inl rfl)
      have := hf i
      rw [P.val] at this
      rw [abs_of_nonpos c]
      rcases hi with hi | hi
      · rw [hi] at this; linarith
      · rw [hi] at this ⊢; linarith
  refine ⟨a, a0, fun z => ?_⟩
  have := LinearMap.congr_fun ha z
  have e : f (z, 0) - |f (0, 1)| * m z = ∑ R, a R * h R z := by
    refine Eq.trans this ?_
    simp
  linarith

/-- the two caps are facets -/
theorem Fold.cap (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∃ k, ∃ β : ℝ, 0 < β ∧ ∀ z t, y k (z, t) = β * (m z + σ * t) := by
  have s2 : σ * σ = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  let g : Dual ℝ (F × ℝ) := m.comp (LinearMap.fst ℝ F ℝ) + σ • LinearMap.snd ℝ F ℝ
  have hg : ∀ z t, g (z, t) = m z + σ * t := fun z t => by simp [g]
  have gx : ∀ i, g (x i) = m (q (r i)) * (1 + σ * ε i) := fun i => by rw [P.eq, hg]; ring
  obtain ⟨k, hk⟩ := C.sub g (fun i => by
    rw [gx]; refine mul_nonneg (P.nn _) ?_
    rcases hσ with e | e <;> rcases P.sg i with e' | e' <;> rw [e, e'] <;> norm_num) fun e => by
      have := hg 0 1
      rw [e, map_zero, zero_add, mul_one] at this
      rw [← show (0:Dual ℝ (F × ℝ)) (0, 1) = σ from this] at s2
      simp at s2
  have h1 : ∀ z, y k (z, 0) = σ * y k (0, 1) * m z := by
    have : (y k).comp (LinearMap.inl ℝ F ℝ) = (σ * y k (0, 1)) • m := B.zero _ _ fun j => by
      show y k (q j, 0) = σ * y k (0, 1) * m (q j)
      obtain ⟨i, rfl, hi⟩ := P.ex j (-σ) (by rcases hσ with e | e <;> rw [e] <;> norm_num)
      have h0 : g (x i) = 0 := by
        rw [gx]; rcases hi with hi | hi
        · rw [hi]; linear_combination (-m (q (r i))) * s2
        · rw [hi, zero_mul]
      have := hk i h0
      rw [P.val] at this
      rcases hi with hi | hi
      · rw [hi] at this; linarith
      · rw [hi] at this ⊢; linarith
    exact fun z => LinearMap.congr_fun this z
  have h2 : ∀ z t, y k (z, t) = σ * y k (0, 1) * (m z + σ * t) := fun z t => by
    rw [split, h1]; linear_combination (-t * y k (0, 1)) * s2
  refine ⟨k, σ * y k (0, 1), ?_, h2⟩
  have h3 : σ * y k (0, 1) ≠ 0 := fun e => C.ne k (LinearMap.ext fun z => by rw [show z = (z.1, z.2) from rfl, h2, e, zero_mul]; rfl)
  refine lt_of_le_of_ne ?_ (Ne.symm h3)
  by_contra hc
  push Not at hc
  refine P.m0 (B.zero _ _ fun j => ?_)
  obtain ⟨i, rfl, hi⟩ := P.ex j σ hσ
  rcases hi with hi | hi
  · have h4 := C.nn i k
    rw [P.eq, h2, hi] at h4
    have h5 : m (q (r i)) + σ * (σ * m (q (r i))) = 2 * m (q (r i)) := by linear_combination m (q (r i)) * s2
    rw [h5] at h4
    have := P.nn (r i)
    show m (q (r i)) = 0
    nlinarith
  · exact hi

/-- each facet of the base that is not the zero set of m gives a facet -/
theorem Fold.side (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (R : L) (hR : ∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) : ∃ k, ∃ β : ℝ, 0 < β ∧ ∀ z t, y k (z, t) = β * h R z := by
  let g : Dual ℝ (F × ℝ) := (h R).comp (LinearMap.fst ℝ F ℝ)
  have gx : ∀ i, g (x i) = h R (q (r i)) := fun i => by rw [P.eq]; rfl
  obtain ⟨k, hk⟩ := C.sub g (fun i => by rw [gx]; exact B.nn _ _) fun e => B.ne R (LinearMap.ext fun z => LinearMap.congr_fun e (z, 0))
  have hb : y k (0, 1) = 0 := by
    obtain ⟨j, j1, j2⟩ := hR
    obtain ⟨i, hi, e⟩ := P.ex j 1 (Or.inl rfl)
    obtain ⟨i', hi', e'⟩ := P.ex j (-1) (Or.inr rfl)
    have a1 := hk i (by rw [gx, hi, j1])
    have a2 := hk i' (by rw [gx, hi', j1])
    rw [P.val, hi, e.resolve_right j2] at a1
    rw [P.val, hi', e'.resolve_right j2] at a2
    have : m (q j) * y k (0, 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left j2
  obtain ⟨c, hc⟩ := B.rk R ((y k).comp (LinearMap.inl ℝ F ℝ)) fun j hj => by
    obtain ⟨i, rfl, -⟩ := P.ex j 1 (Or.inl rfl)
    have := hk i (by rw [gx, hj])
    rw [P.val, hb, mul_zero, add_zero] at this
    exact this
  have h2 : ∀ z t, y k (z, t) = c * h R z := fun z t => by
    rw [split, hb, mul_zero, add_zero]; exact LinearMap.congr_fun hc z
  refine ⟨k, c, ?_, h2⟩
  have h3 : c ≠ 0 := fun e => C.ne k (LinearMap.ext fun z => by rw [show z = (z.1, z.2) from rfl, h2, e, zero_mul]; rfl)
  refine lt_of_le_of_ne ?_ (Ne.symm h3)
  by_contra hc
  push Not at hc
  refine B.ne R (B.zero _ _ fun j => ?_)
  obtain ⟨i, rfl, -⟩ := P.ex j 1 (Or.inl rfl)
  have h4 := C.nn i k
  rw [P.eq, h2] at h4
  have := B.nn (r i) R
  show h R (q (r i)) = 0
  nlinarith

/-- **LIFT LEMMA.** A path N_t of the base matrix with the height column, on which a cycle ratio goes to 0, gives such a path of the folded prism. -/
theorem Fold.lift (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (T : ℝ) (N : ℝ → J → Option L → ℝ) (T0 : 0 < T)
    (hc : ∀ j c, Continuous fun t => N t j c) (h0 : ∀ j c, N 0 j c = hat q h m j c) (h1 : ∀ t, 0 ≤ t → t < T → Rk 4 (N t) ∧ Same (hat q h m) (N t))
    (hcy : Cyc (hat q h m) (N T)) (hp : ∀ R c, (∀ j, h R (q j) = c * m (q j)) → ∀ t j, N t j (some R) = c * N t j none) : Esc 5 (sl x y) := by
  classical
  choose a a0 ha using fun k => P.form B (y k) (fun i => C.nn i k)
  let M : ℝ → ι → κ → ℝ := fun t i k => ∑ R, a k R * N t (r i) (some R) + (|y k (0, 1)| + y k (0, 1) * ε i) * N t (r i) none
  have hb : ∀ k i, 0 ≤ |y k (0, 1)| + y k (0, 1) * ε i := fun k i => by
    rcases P.sg i with e | e <;> rw [e]
    · linarith [neg_abs_le (y k (0, 1))]
    · linarith [le_abs_self (y k (0, 1))]
  have hS : ∀ i k, sl x y i k = ∑ R, a k R * h R (q (r i)) + (|y k (0, 1)| + y k (0, 1) * ε i) * m (q (r i)) := fun i k => by
    show y k (x i) = _
    rw [P.val, ha]; ring
  -- the columns of the cycle
  have col : ∀ c : Option L, ∃ k, ∃ γ : ℝ, 0 < γ ∧ ∀ t i, (hat q h m (r i) c ≠ 0 → ε i = -1 ∨ m (q (r i)) = 0) → hat q h m (r i) c ≠ 0 → M t i k = γ * N t (r i) c := by
    obtain ⟨k, β, β0, hk⟩ := P.cap B C (-1) (Or.inr rfl)
    have kb : y k (0, 1) = -β := by rw [hk, map_zero]; ring
    have ka : ∀ R, a k R = 0 := fun R => by
      have e : ∀ j, a k R * h R (q j) = 0 := fun j => by
        have := ha k (q j)
        rw [hk, kb, abs_neg, abs_of_pos β0] at this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => mul_nonneg (a0 k R) (B.nn j R)).1 (by linarith) R (Finset.mem_univ _)
      by_contra hne
      exact B.ne R (B.zero _ _ fun j => (mul_eq_zero.1 (e j)).resolve_left hne)
    have low : ∀ t i, (ε i = -1 ∨ m (q (r i)) = 0) → m (q (r i)) ≠ 0 → M t i k = 2 * β * N t (r i) none := fun t i h1 h2 => by
      show ∑ R, a k R * N t (r i) (some R) + (|y k (0, 1)| + y k (0, 1) * ε i) * N t (r i) none = _
      rw [Finset.sum_eq_zero fun R _ => by rw [ka, zero_mul], kb, abs_neg, abs_of_pos β0, h1.resolve_right h2]; ring
    rintro (_ | R)
    · exact ⟨k, 2 * β, by positivity, fun t i h1 h2 => low t i (h1 h2) h2⟩
    by_cases hR : ∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0
    · obtain ⟨k', β', β0', hk'⟩ := P.side B C R hR
      have kb' : y k' (0, 1) = 0 := by rw [hk', map_zero, mul_zero]
      have ka' : ∀ R', R' ≠ R → a k' R' = 0 := fun R' hne => by
        by_contra q'
        refine hne (B.irr R R' fun j hj => ?_).symm
        have := ha k' (q j)
        rw [hk', kb', abs_zero, zero_mul, add_zero, hj, mul_zero] at this
        have := (Finset.sum_eq_zero_iff_of_nonneg fun R _ => mul_nonneg (a0 k' R) (B.nn j R)).1 this.symm R' (Finset.mem_univ _)
        exact (mul_eq_zero.1 this).resolve_left q'
      have hs : ∀ f : L → ℝ, ∑ R', a k' R' * f R' = a k' R * f R := fun f =>
        Finset.sum_eq_single R (fun R' _ hne => by rw [ka' R' hne, zero_mul]) fun e => absurd (Finset.mem_univ R) e
      refine ⟨k', a k' R, lt_of_le_of_ne (a0 _ _) fun e => ?_, fun t i _ _ => ?_⟩
      · refine B.ne R (B.zero _ _ fun j => ?_)
        have := ha k' (q j)
        rw [hk', kb', hs fun R' => h R' (q j), ← e, abs_zero, zero_mul, zero_mul, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_left β0'.ne'
      · show ∑ R, a k' R * N t (r i) (some R) + (|y k' (0, 1)| + y k' (0, 1) * ε i) * N t (r i) none = _
        rw [hs fun R' => N t (r i) (some R'), kb']; simp
    · push Not at hR
      obtain ⟨c, hc'⟩ := B.rk R m hR
      have c0 : c ≠ 0 := fun e => P.m0 (by rw [hc', e, zero_smul])
      have e1 : ∀ j, h R (q j) = c⁻¹ * m (q j) := fun j => by rw [hc']; show _ = c⁻¹ * (c * _); rw [inv_mul_cancel_left₀ c0]
      have cp : 0 < c := by
        refine lt_of_le_of_ne ?_ c0.symm
        by_contra hneg
        push Not at hneg
        refine B.ne R (B.zero _ _ fun j => ?_)
        have h3 := P.nn j
        rw [hc'] at h3
        have h4 : 0 ≤ c * h R (q j) := h3
        have := B.nn j R
        show h R (q j) = 0
        nlinarith
      refine ⟨k, 2 * β * c, by positivity, fun t i h1 h2 => ?_⟩
      have h3 : m (q (r i)) ≠ 0 := fun e => h2 (by show h R (q (r i)) = 0; rw [e1, e, mul_zero])
      rw [low t i (h1 h2) h3, hp R c⁻¹ e1, mul_assoc (2 * β), mul_inv_cancel_left₀ c0]
  choose K γ γ0 hK using col
  choose rep re1 re2 using fun j => P.ex j (-1) (Or.inr rfl)
  obtain ⟨p, u, A, s, c1, c2, c3, c4⟩ := hcy
  have hK' : ∀ t j c, hat q h m j c ≠ 0 → M t (rep j) (K c) = γ c * N t j c := fun t j c hne => by
    have := hK c t (rep j) (fun _ => by rw [re1]; exact re2 j) (by rwa [re1])
    rwa [re1] at this
  have M0 : ∀ i k, M 0 i k = sl x y i k := fun i k => by
    rw [hS]
    show ∑ R, a k R * N 0 (r i) (some R) + (|y k (0, 1)| + y k (0, 1) * ε i) * N 0 (r i) none = _
    rw [h0]; simp only [h0]; rfl
  have same : ∀ t, 0 ≤ t → t < T → Same (sl x y) (M t) := fun t t0 t1 i k => by
    obtain ⟨-, h2⟩ := h1 t t0 t1
    have nnN : ∀ c, 0 ≤ N t (r i) c := fun c => by
      by_cases e : hat q h m (r i) c = 0
      · exact ((h2 (r i) c).1 e).ge
      · exact ((h2 (r i) c).2 e).le
    have n1 : ∀ R ∈ Finset.univ, 0 ≤ a k R * N t (r i) (some R) := fun R _ => mul_nonneg (a0 k R) (nnN _)
    have n2 := mul_nonneg (hb k i) (nnN none)
    have o1 : ∀ R ∈ Finset.univ, 0 ≤ a k R * h R (q (r i)) := fun R _ => mul_nonneg (a0 k R) (B.nn _ _)
    have o2 := mul_nonneg (hb k i) (P.nn (r i))
    rw [hS]
    constructor
    · intro e
      have e1 := (Finset.sum_eq_zero_iff_of_nonneg o1).1 (by linarith [Finset.sum_nonneg o1])
      have e2 : (|y k (0, 1)| + y k (0, 1) * ε i) * m (q (r i)) = 0 := by linarith [Finset.sum_nonneg o1]
      show ∑ R, a k R * N t (r i) (some R) + (|y k (0, 1)| + y k (0, 1) * ε i) * N t (r i) none = 0
      rw [Finset.sum_eq_zero fun R hR => ?_, zero_add]
      · rcases mul_eq_zero.1 e2 with e | e
        · rw [e, zero_mul]
        · rw [(h2 (r i) none).1 e, mul_zero]
      · rcases mul_eq_zero.1 (e1 R hR) with e | e
        · rw [e, zero_mul]
        · rw [(h2 (r i) (some R)).1 e, mul_zero]
    · intro hne
      refine lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg n1) n2) fun e => hne ?_
      have e' : ∑ R, a k R * N t (r i) (some R) + (|y k (0, 1)| + y k (0, 1) * ε i) * N t (r i) none = 0 := e.symm
      have e1 := (Finset.sum_eq_zero_iff_of_nonneg n1).1 (by linarith [Finset.sum_nonneg n1])
      have e2 : (|y k (0, 1)| + y k (0, 1) * ε i) * N t (r i) none = 0 := by linarith [Finset.sum_nonneg n1]
      rw [Finset.sum_eq_zero fun R hR => ?_, zero_add]
      · rcases mul_eq_zero.1 e2 with e | e
        · rw [e, zero_mul]
        · have : m (q (r i)) = 0 := by by_contra w; exact ((h2 (r i) none).2 w).ne' e
          rw [this, mul_zero]
      · rcases mul_eq_zero.1 (e1 R hR) with e | e
        · rw [e, zero_mul]
        · have : h R (q (r i)) = 0 := by by_contra w; exact ((h2 (r i) (some R)).2 w).ne' e
          rw [this, mul_zero]
  refine ⟨T, M, T0, fun i k => ?_, M0, fun t t0 t1 => ⟨?_, same t t0 t1⟩, p, fun j => rep (u j), fun j => K (A j), s, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · exact (continuous_finsetSum _ fun R _ => continuous_const.mul (hc _ _)).add (continuous_const.mul (hc _ _))
  · obtain ⟨⟨X, Y, hX⟩, -⟩ := h1 t t0 t1
    refine ⟨fun i => Fin.cons (ε i * N t (r i) none) (X (r i)), fun k => Fin.cons (y k (0, 1)) (∑ R, a k R • Y (some R) + |y k (0, 1)| • Y none), fun i k => ?_⟩
    show ∑ R, a k R * N t (r i) (some R) + (|y k (0, 1)| + y k (0, 1) * ε i) * N t (r i) none = _
    show _ = Matrix.vecCons _ _ ⬝ᵥ Matrix.vecCons _ _
    rw [Matrix.cons_dotProduct_cons, dotProduct_add, dotProduct_sum, dotProduct_smul, ← hX, smul_eq_mul]
    simp only [dotProduct_smul, ← hX, smul_eq_mul]
    ring
  · rw [← M0, hK' _ _ _ (c1 j), h0]; exact mul_ne_zero (γ0 _).ne' (c1 j)
  · rw [← M0, hK' _ _ _ (c2 j), h0]; exact mul_ne_zero (γ0 _).ne' (c2 j)
  · rw [Finset.prod_congr rfl fun j _ => hK' T (u j) (A j) (c1 j), Finset.prod_mul_distrib, c3, mul_zero]
  · rw [Finset.prod_congr rfl fun j _ => hK' T (u j) (A (s j)) (c2 j), Finset.prod_mul_distrib]
    exact mul_ne_zero (Finset.prod_pos fun j _ => γ0 _).ne' c4

/-- a slide of the base gives an escape of the folded prism -/
theorem Fold.of_slide [FiniteDimensional ℝ F] (hd : finrank ℝ F = 4) (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (H : Slide q h) : Esc 5 (sl x y) := by
  classical
  obtain ⟨T, u, g, T0, h1, h2⟩ := H
  obtain ⟨μ, μ0, hμ⟩ := B.gen m P.nn
  let D : ℝ → J → L → ℝ := fun t => sl (fun i => q i + t • u i) fun k => h k + t • g k
  let N : ℝ → J → Option L → ℝ := fun t j c => c.elim (∑ R, μ R * D t j R) fun R => D t j R
  have cD : ∀ j R, Continuous fun t => D t j R := fun j k => by
    have : (fun t : ℝ => D t j k) = fun t => h k (q j) + t * h k (u j) + t * (g k (q j) + t * g k (u j)) := by
      funext t; show (h k + t • g k) (q j + t • u j) = _; simp [mul_add]
    rw [this]; fun_prop
  have D0 : ∀ j R, D 0 j R = h R (q j) := fun j k => by show (h k + (0:ℝ) • g k) (q j + (0:ℝ) • u j) = _; simp
  have hm : ∀ j, m (q j) = ∑ R, μ R * h R (q j) := fun j => by rw [hμ]; simp
  have same : ∀ t, 0 ≤ t → t < T → Same (hat q h m) (N t) := fun t t0 t1 j c => by
    have hD : Same (sl q h) (D t) := h1 t t0 t1
    have nn : ∀ R, 0 ≤ D t j R := fun R => by
      by_cases e : h R (q j) = 0
      · exact ((hD j R).1 e).ge
      · exact ((hD j R).2 e).le
    rcases c with _ | R
    · show (m (q j) = 0 → ∑ R, μ R * D t j R = 0) ∧ (m (q j) ≠ 0 → 0 < ∑ R, μ R * D t j R)
      have o1 : ∀ R ∈ Finset.univ, 0 ≤ μ R * h R (q j) := fun R _ => mul_nonneg (μ0 R) (B.nn _ _)
      have n1 : ∀ R ∈ Finset.univ, 0 ≤ μ R * D t j R := fun R _ => mul_nonneg (μ0 R) (nn R)
      rw [hm]
      constructor
      · intro e
        refine Finset.sum_eq_zero fun R hR => ?_
        rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg o1).1 e R hR) with e | e
        · rw [e, zero_mul]
        · rw [(hD j R).1 e, mul_zero]
      · intro hne
        refine lt_of_le_of_ne (Finset.sum_nonneg n1) fun e => hne (Finset.sum_eq_zero fun R hR => ?_)
        rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg n1).1 e.symm R hR) with e | e
        · rw [e, zero_mul]
        · have : h R (q j) = 0 := by by_contra w; exact ((hD j R).2 w).ne' e
          rw [this, mul_zero]
    · exact hD j R
  refine P.lift B C T N T0 (fun j c => ?_) (fun j c => ?_) (fun t t0 t1 => ⟨?_, same t t0 t1⟩) ?_ fun R c hc t j => ?_
  · rcases c with _ | R
    · exact continuous_finsetSum _ fun R _ => continuous_const.mul (cD j R)
    · exact cD j R
  · rcases c with _ | R
    · show ∑ R, μ R * D 0 j R = m (q j)
      rw [hm]; exact Finset.sum_congr rfl fun R _ => by rw [D0]
    · exact D0 j R
  · have := Rk.of_dual hd (fun i => q i + t • u i) fun c : Option L => c.elim (∑ R, μ R • (h R + t • g R)) fun R => h R + t • g R
    convert this using 3 with j c
    rcases c with _ | R
    · show ∑ R, μ R * D t j R = (∑ R, μ R • (h R + t • g R)) (q j + t • u j)
      rw [LinearMap.sum_apply]; rfl
    · rfl
  · obtain ⟨p, a, A, s, c1, c2, c3, c4⟩ := h2
    exact ⟨p, a, fun j => some (A j), s, c1, c2, c3, c4⟩
  · -- m is c⁻¹ h_R, so only R occurs in m
    have c0 : c ≠ 0 := fun e => B.ne R (B.zero _ _ fun j => by rw [hc, e, zero_mul]; rfl)
    have hz : ∀ R', R' ≠ R → μ R' = 0 := fun R' hne => by
      by_contra w
      refine hne (B.irr R R' fun j hj => ?_).symm
      have e : m (q j) = 0 := by rw [hc] at hj; exact (mul_eq_zero.1 hj).resolve_left c0
      rw [hm] at e
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => mul_nonneg (μ0 R) (B.nn _ _)).1 e R' (Finset.mem_univ _))).resolve_left w
    have hs : ∀ f : L → ℝ, ∑ R', μ R' * f R' = μ R * f R := fun f =>
      Finset.sum_eq_single R (fun R' _ hne => by rw [hz R' hne, zero_mul]) fun e => absurd (Finset.mem_univ R) e
    obtain ⟨j0, hj0⟩ : ∃ j, h R (q j) ≠ 0 := by
      by_contra w; push Not at w; exact B.ne R (B.zero _ _ w)
    have e1 : c * μ R = 1 := by
      have := hc j0
      rw [hm, hs, ← mul_assoc] at this
      exact mul_right_cancel₀ hj0 (by rw [one_mul]; exact this.symm)
    show D t j R = c * ∑ R', μ R' * D t j R'
    rw [hs fun R' => D t j R', ← mul_assoc, e1, one_mul]

/-- the move of the height form alone: m_s = (1 - s) m + s k -/
theorem Fold.of_move [FiniteDimensional ℝ F] (hd : finrank ℝ F = 4) (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (k : Dual ℝ F) (hk : ∀ j, 0 ≤ k (q j)) (hG : ∀ j, m (q j) = 0 → k (q j) = 0)
    (R : L) (u v : J) (u1 : m (q u) ≠ 0) (v1 : m (q v) ≠ 0) (u2 : h R (q u) ≠ 0) (v2 : h R (q v) ≠ 0) (ku : k (q u) ≠ 0) (kv : k (q v) = 0) : Esc 5 (sl x y) := by
  classical
  let N : ℝ → J → Option L → ℝ := fun t j c => c.elim ((1 - t) * m (q j) + t * k (q j)) fun R => h R (q j)
  refine P.lift B C 1 N one_pos (fun j c => ?_) (fun j c => ?_) (fun t t0 t1 => ⟨?_, fun j c => ?_⟩) ?_ fun R c hc => ?_
  · rcases c with _ | R
    · show Continuous fun t : ℝ => (1 - t) * m (q j) + t * k (q j)
      fun_prop
    · exact continuous_const
  · rcases c with _ | R
    · show (1 - 0) * m (q j) + 0 * k (q j) = m (q j); ring
    · rfl
  · have := Rk.of_dual hd q fun c : Option L => c.elim ((1 - t) • m + t • k) fun R => h R
    convert this using 3 with j c
    rcases c with _ | R <;> rfl
  · rcases c with _ | R
    · show (m (q j) = 0 → (1 - t) * m (q j) + t * k (q j) = 0) ∧ (m (q j) ≠ 0 → 0 < (1 - t) * m (q j) + t * k (q j))
      refine ⟨fun e => by rw [e, hG j e]; ring, fun e => ?_⟩
      have a1 : 0 < (1 - t) * m (q j) := mul_pos (by linarith) (lt_of_le_of_ne (P.nn j) (Ne.symm e))
      have a2 := mul_nonneg t0 (hk j)
      linarith
    · exact ⟨fun e => e, fun e => lt_of_le_of_ne (B.nn _ _) (Ne.symm e)⟩
  · have n1 : ∀ j, N 1 j none = k (q j) := fun j => by show (1 - 1) * m (q j) + 1 * k (q j) = _; ring
    refine ⟨2, ![v, u], ![none, some R], Equiv.swap 0 1, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j; exacts [v1, u2]
    · intro j; fin_cases j; exacts [v2, u1]
    · rw [Fin.prod_univ_two]; show N 1 v none * _ = 0; rw [n1, kv, zero_mul]
    · rw [Fin.prod_univ_two]; show h R (q v) * N 1 u none ≠ 0; rw [n1]; exact mul_ne_zero v2 ku
  · -- m is not a multiple of a facet form
    exfalso
    have c0 : c ≠ 0 := fun e => B.ne R (B.zero _ _ fun j => by rw [hc, e, zero_mul]; rfl)
    obtain ⟨a, ha⟩ := B.rk R k fun j hj => hG j (by rw [hc] at hj; exact (mul_eq_zero.1 hj).resolve_left c0)
    have e1 : k (q v) = a * (c * m (q v)) := by rw [ha, ← hc]; rfl
    have e2 : k (q u) = a * (c * m (q u)) := by rw [ha, ← hc]; rfl
    rw [kv] at e1
    have : a = 0 := (mul_eq_zero.1 e1.symm).resolve_right (mul_ne_zero c0 v1)
    exact ku (by rw [e2, this, zero_mul])

/-! ## The facets of the folded prism -/
def SideP (x : ι → F × ℝ) (y : κ → Dual ℝ (F × ℝ)) (q : J → F) (h : L → Dual ℝ F) (r : ι → J) (k : κ) (R : L) : Prop := ∀ i, y k (x i) = 0 ↔ h R (q (r i)) = 0

def CapP (x : ι → F × ℝ) (y : κ → Dual ℝ (F × ℝ)) (q : J → F) (m : Dual ℝ F) (r : ι → J) (ε : ι → ℝ) (k : κ) (σ : ℝ) : Prop := ∀ i, y k (x i) = 0 ↔ m (q (r i)) = 0 ∨ ε i = -σ

theorem Fold.capP (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∃ k, CapP x y q m r ε k σ := by
  obtain ⟨k, β, β0, hk⟩ := P.cap B C σ hσ
  refine ⟨k, fun i => ?_⟩
  rw [P.eq, hk, mul_eq_zero, or_iff_right β0.ne', show m (q (r i)) + σ * (ε i * m (q (r i))) = m (q (r i)) * (1 + σ * ε i) by ring, mul_eq_zero]
  refine or_congr_right ?_
  rcases hσ with e | e <;> rcases P.sg i with e' | e' <;> rw [e, e'] <;> norm_num

theorem Fold.sideP (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (R : L) (hR : ∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) : ∃ k, SideP x y q h r k R := by
  obtain ⟨k, β, β0, hk⟩ := P.side B C R hR
  exact ⟨k, fun i => by rw [P.eq, hk, mul_eq_zero, or_iff_right β0.ne']⟩

theorem Fold.facets (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (k : κ) :
    (∃ R, (∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) ∧ SideP x y q h r k R) ∨ CapP x y q m r ε k 1 ∨ CapP x y q m r ε k (-1) := by
  obtain ⟨a, a0, ha⟩ := P.form B (y k) fun i => C.nn i k
  -- the caps
  have cap : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (∀ i, y k (x i) = 0 → m (q (r i)) = 0 ∨ ε i = -σ) → CapP x y q m r ε k σ := fun σ hσ hz => by
    obtain ⟨k', hk'⟩ := P.capP B C σ hσ
    have : k = k' := C.irr k k' fun i hi => (hk' i).2 (hz i hi)
    rw [this]; exact hk'
  have pos : ∀ i, y k (x i) = ∑ R, a R * h R (q (r i)) + (|y k (0, 1)| + y k (0, 1) * ε i) * m (q (r i)) := fun i => by rw [P.val, ha]; ring
  have o1 : ∀ i, 0 ≤ ∑ R, a R * h R (q (r i)) := fun i => Finset.sum_nonneg fun R _ => mul_nonneg (a0 R) (B.nn _ _)
  by_cases hb : y k (0, 1) = 0
  · left
    have hv : ∀ i, y k (x i) = ∑ R, a R * h R (q (r i)) := fun i => by rw [pos, hb]; simp
    obtain ⟨R, hR⟩ : ∃ R, a R ≠ 0 := by
      by_contra w; push Not at w
      exact C.ne k (C.zero _ _ fun i => by rw [hv]; exact Finset.sum_eq_zero fun R _ => by rw [w, zero_mul])
    have h1 : ∀ i, y k (x i) = 0 → h R (q (r i)) = 0 := fun i hi => by
      rw [hv] at hi
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => mul_nonneg (a0 R) (B.nn _ _)).1 hi R (Finset.mem_univ _))).resolve_left hR
    have h2 : ∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0 := by
      by_contra w; push Not at w
      obtain ⟨k1, β, β0, e1⟩ := P.cap B C 1 (Or.inl rfl)
      have : k = k1 := C.irr k k1 fun i hi => by rw [P.eq, e1, w _ (h1 i hi)]; ring
      rw [this, e1, map_zero] at hb
      linarith
    obtain ⟨k', hk'⟩ := P.sideP B C R h2
    refine ⟨R, h2, ?_⟩
    rw [C.irr k k' fun i hi => (hk' i).2 (h1 i hi)]; exact hk'
  · right
    rcases lt_or_gt_of_ne hb with c | c
    · right
      refine cap (-1) (Or.inr rfl) fun i hi => ?_
      rcases P.sg i with e | e
      · right; rw [e]; norm_num
      · left
        rw [pos, abs_of_neg c, e] at hi
        have := o1 i; have := P.nn (r i)
        have : (-y k (0, 1) + y k (0, 1) * -1) * m (q (r i)) = 0 := le_antisymm (by linarith) (mul_nonneg (by linarith) (P.nn _))
        exact (mul_eq_zero.1 this).resolve_left (by intro e; exact hb (by linarith))
    · left
      refine cap 1 (Or.inl rfl) fun i hi => ?_
      rcases P.sg i with e | e
      · left
        rw [pos, abs_of_pos c, e] at hi
        have := o1 i; have := P.nn (r i)
        have : (y k (0, 1) + y k (0, 1) * 1) * m (q (r i)) = 0 := le_antisymm (by linarith) (mul_nonneg (by linarith) (P.nn _))
        exact (mul_eq_zero.1 this).resolve_left (by intro e; exact hb (by linarith))
      · right; exact e

/-- the number of facets -/
theorem Fold.card_le (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) : Fintype.card κ ≤ Fintype.card L + 2 ∧ ((∃ R, ∀ j, h R (q j) = 0 → m (q j) = 0) → Fintype.card κ ≤ Fintype.card L + 1) := by
  classical
  have key : ∀ k, ∃ c : Option (Option L), (∀ R, c = some (some R) → (∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) ∧ SideP x y q h r k R) ∧ (c = some none → CapP x y q m r ε k 1) ∧ (c = none → CapP x y q m r ε k (-1)) := fun k => by
    rcases P.facets B C k with ⟨R, h1, h2⟩ | h1 | h1
    · exact ⟨some (some R), fun R' e => by cases e; exact ⟨h1, h2⟩, fun e => (by cases e), fun e => by cases e⟩
    · exact ⟨some none, fun R' e => (by cases e), fun _ => h1, fun e => by cases e⟩
    · exact ⟨none, fun R' e => (by cases e), fun e => (by cases e), fun _ => h1⟩
  choose c c1 c2 c3 using key
  have inj : Function.Injective c := fun k k' e => by
    refine C.irr k k' fun i hi => ?_
    rcases hc : c k with _ | _ | R
    · exact (c3 k' (e ▸ hc) i).2 ((c3 k hc i).1 hi)
    · exact (c2 k' (e ▸ hc) i).2 ((c2 k hc i).1 hi)
    · exact ((c1 k' R (e ▸ hc)).2 i).2 (((c1 k R hc).2 i).1 hi)
  constructor
  · have := Fintype.card_le_of_injective c inj
    rwa [Fintype.card_option, Fintype.card_option] at this
  · rintro ⟨R, hR⟩
    have h1 : Finset.univ.image c ⊆ Finset.univ.erase (some (some R)) := fun z hz => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
      obtain ⟨⟨j, j1, j2⟩, -⟩ := c1 k R e
      exact j2 (hR j j1)
    have := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_option, Fintype.card_option] at this
    omega

end

end PT4.M4

open Module

set_option linter.unusedSectionVars false

namespace PT4.M4

section

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

/-- among seven columns of a matrix of rank ≤ 5 there is a relation that does not use the column i₀ -/
theorem rel7 {M : ι → κ → ℝ} (hM : Rk 5 M) (e : Fin 7 → κ) (i₀ : Fin 7) : ∃ l : Fin 7 → ℝ, l ≠ 0 ∧ l i₀ = 0 ∧ ∀ i, ∑ j, l j * M i (e j) = 0 := by
  obtain ⟨X, Y, hX⟩ := hM
  let Φ : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) × ℝ := (∑ j, LinearMap.smulRight (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) j) (Y (e j)) : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)).prod (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i₀)
  have hk : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨l, hl, l0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h1 : Φ l = 0 := hl
  have h2 : ∑ j, l j • Y (e j) = 0 := by
    have := congrArg Prod.fst h1
    simpa [Φ] using this
  refine ⟨l, l0, congrArg Prod.snd h1, fun i => ?_⟩
  have : X i ⬝ᵥ ∑ j, l j • Y (e j) = ∑ j, l j * M i (e j) := by
    rw [dotProduct_sum]; exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, hX, smul_eq_mul]
  rw [← this, h2, dotProduct_zero]

/-- the row i of the matrix is positive on s and 0 off s -/
def Row (M : ι → κ → ℝ) (e : Fin 7 → κ) (i : ι) (s : Finset (Fin 7)) : Prop := ∀ j, (j ∈ s → 0 < M i (e j)) ∧ (j ∉ s → M i (e j) = 0)

theorem Row.same {S M : ι → κ → ℝ} {e : Fin 7 → κ} {i : ι} {s : Finset (Fin 7)} (h : Row S e i s) (hs : Same S M) : Row M e i s :=
  fun j => ⟨fun q => (hs _ _).2 ((h j).1 q).ne', fun q => (hs _ _).1 ((h j).2 q)⟩

/-- two columns a, b carry the relation in the row i -/
theorem Row.two {M : ι → κ → ℝ} {e : Fin 7 → κ} {i : ι} {s : Finset (Fin 7)} (h : Row M e i s) {l : Fin 7 → ℝ} (hl : ∑ j, l j * M i (e j) = 0) (a b : Fin 7) (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (h0 : ∀ j ∈ s, j ≠ a → j ≠ b → l j = 0) : l a * M i (e a) + l b * M i (e b) = 0 ∧ (l a = 0 → l b = 0) ∧ (0 < l a → l b < 0) ∧ (l a < 0 → 0 < l b) := by
  have h1 : l a * M i (e a) + l b * M i (e b) = 0 := by
    rw [← hl]
    refine (Finset.sum_eq_add (s := Finset.univ) (f := fun j => l j * M i (e j)) a b hab (fun j _ hj => ?_) (fun q => absurd (Finset.mem_univ _) q) fun q => absurd (Finset.mem_univ _) q).symm
    by_cases hjs : j ∈ s
    · rw [h0 j hjs hj.1 hj.2, zero_mul]
    · rw [(h j).2 hjs, mul_zero]
  have pa := (h a).1 ha
  have pb := (h b).1 hb
  refine ⟨h1, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [q, zero_mul, zero_add] at h1; exact (mul_eq_zero.1 h1).resolve_right pb.ne'
  · by_contra w; push Not at w
    have := mul_pos q pa; have := mul_nonneg w pb.le; linarith
  · by_contra w; push Not at w
    have := mul_neg_of_neg_of_pos q pa; have := mul_nonpos_of_nonpos_of_nonneg w pb.le; linarith

theorem Row.pr {M : ι → κ → ℝ} {e : Fin 7 → κ} {i : ι} {s : Finset (Fin 7)} (h : Row M e i s) {l : Fin 7 → ℝ} (hl : ∑ j, l j * M i (e j) = 0) (a b : Fin 7) (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (h0 : ∀ j ∈ s, j = a ∨ j = b) : l a * M i (e a) + l b * M i (e b) = 0 ∧ (l a = 0 → l b = 0) ∧ (0 < l a → l b < 0) ∧ (l a < 0 → 0 < l b) :=
  h.two hl a b hab ha hb fun j hj w1 w2 => absurd (h0 j hj) (not_or.2 ⟨w1, w2⟩)

theorem Row.tri {M : ι → κ → ℝ} {e : Fin 7 → κ} {i : ι} {s : Finset (Fin 7)} (h : Row M e i s) {l : Fin 7 → ℝ} (hl : ∑ j, l j * M i (e j) = 0) (a b : Fin 7) (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (c : Fin 7) (hc : l c = 0) (h0 : ∀ j ∈ s, j = a ∨ j = b ∨ j = c) : l a * M i (e a) + l b * M i (e b) = 0 ∧ (l a = 0 → l b = 0) ∧ (0 < l a → l b < 0) ∧ (l a < 0 → 0 < l b) :=
  h.two hl a b hab ha hb fun j hj w1 w2 => by rw [((h0 j hj).resolve_left w1).resolve_left w2, hc]

/-- the last step: the relations fix the matrix -/
theorem Cfg.finish {x : ι → E} {y : κ → Dual ℝ E} [FiniteDimensional ℝ E] (C : Cfg x y) (hd : finrank ℝ E = 5) (e : Fin 7 → κ) (he : Function.Surjective e) (c1 c2 : Fin 7 → ℝ)
    (h12 : ∃ a b, c1 a ≠ 0 ∧ c2 a = 0 ∧ c2 b ≠ 0 ∧ c1 b = 0) (r1 : ∀ i, ∑ j, c1 j * sl x y i (e j) = 0) (r2 : ∀ i, ∑ j, c2 j * sl x y i (e j) = 0)
    {S' : ι → κ → ℝ} (hs : Same (sl x y) S') (l1 l2 : Fin 7 → ℝ) (q1 : ∀ i, ∑ j, l1 j * S' i (e j) = 0) (q2 : ∀ i, ∑ j, l2 j * S' i (e j) = 0)
    (hsc : ∀ j, ∃ s : ℝ, 0 < s ∧ c1 j * s = l1 j ∧ c2 j * s = l2 j) :
    ∃ (a : ι → ℝ) (b : κ → ℝ), (∀ i, 0 < a i) ∧ (∀ k, 0 < b k) ∧ ∀ i k, S' i k = a i * b k * sl x y i k := by
  choose s s0 s1 s2 using hsc
  choose g hg using he
  let D : E →ₗ[ℝ] (Fin 7 → ℝ) := LinearMap.pi fun j => y (e j)
  let Φ : (Fin 7 → ℝ) →ₗ[ℝ] ℝ × ℝ := (∑ j, c1 j • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) j).prod (∑ j, c2 j • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) j)
  have hΦ : ∀ w, Φ w = (∑ j, c1 j * w j, ∑ j, c2 j * w j) := fun w => by simp [Φ]
  have Dinj : LinearMap.ker D = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h1 : ∀ k, y k z = 0 := fun k => by have := congrFun hz (g k); rw [← hg k]; exact this
    have h2 : ∀ f : Dual ℝ E, f z = 0 := fun f => by
      have : f ∈ Submodule.span ℝ (Set.range y) := by rw [C.spand]; trivial
      induction this using Submodule.span_induction with
      | mem f hf => obtain ⟨k, rfl⟩ := hf; exact h1 k
      | zero => rfl
      | add f g _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
      | smul c f _ a => rw [LinearMap.smul_apply, a, smul_zero]
    exact (Module.forall_dual_apply_eq_zero_iff ℝ z).1 h2
  have Φsurj : LinearMap.range Φ = ⊤ := by
    obtain ⟨a, b, a1, a2, b1, b2⟩ := h12
    rw [LinearMap.range_eq_top]
    rintro ⟨u, v⟩
    have ne : a ≠ b := fun q => a1 (by rw [q, b2])
    refine ⟨Pi.single a (u / c1 a) + Pi.single b (v / c2 b), ?_⟩
    rw [hΦ]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [a2, b2, mul_div_cancel₀ _ a1, mul_div_cancel₀ _ b1]; simp
  have hle : LinearMap.range D ≤ LinearMap.ker Φ := by
    rintro _ ⟨z, rfl⟩
    have h1 : ∀ c : Fin 7 → ℝ, (∀ i, ∑ j, c j * sl x y i (e j) = 0) → ∑ j, c j * y (e j) z = 0 := fun c hc => by
      have : (∑ j, c j • y (e j)) = 0 := C.zero _ _ fun i => by
        have := hc i
        simpa [sl] using this
      have := LinearMap.congr_fun this z
      simpa using this
    rw [LinearMap.mem_ker, hΦ]
    exact Prod.ext (h1 c1 r1) (h1 c2 r2)
  have heq : LinearMap.range D = LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker D
    have h2 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Dinj, finrank_bot, hd] at h1
    rw [Φsurj, finrank_top] at h2
    simp at h2
    omega
  have key : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ j, s j * S' i (e j) = a * sl x y i (e j) := fun i => by
    have h1 : (fun j => s j * S' i (e j)) ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, hΦ]
      refine Prod.ext ?_ ?_
      · show ∑ j, c1 j * (s j * S' i (e j)) = 0
        rw [← q1 i]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, s1]
      · show ∑ j, c2 j * (s j * S' i (e j)) = 0
        rw [← q2 i]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, s2]
    rw [← heq] at h1
    obtain ⟨z, hz⟩ := h1
    have hz' : ∀ j, y (e j) z = s j * S' i (e j) := fun j => congrFun hz j
    obtain ⟨a, ha⟩ := C.rkd i z fun k hk => by
      rw [← hg k, hz', (hs i _).1 (by rw [hg]; exact hk), mul_zero]
    have hv : ∀ j, s j * S' i (e j) = a * sl x y i (e j) := fun j => by rw [← hz', ha, map_smul]; rfl
    refine ⟨a, ?_, hv⟩
    obtain ⟨k, hk⟩ : ∃ k, y k (x i) ≠ 0 := by
      by_contra w; push Not at w
      obtain ⟨c, hc⟩ := C.rkd i (x i) fun k _ => w k
      have h2 : ∀ f : Dual ℝ E, f (x i) = 0 := fun f => by
        have : f ∈ Submodule.span ℝ (Set.range y) := by rw [C.spand]; trivial
        induction this using Submodule.span_induction with
        | mem f hf => obtain ⟨k, rfl⟩ := hf; exact w k
        | zero => rfl
        | add f g _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
        | smul c f _ a => rw [LinearMap.smul_apply, a, smul_zero]
      exact C.ned i ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 h2)
    have h3 := hv (g k)
    rw [hg] at h3
    have h4 : 0 < s (g k) * S' i k := mul_pos (s0 _) ((hs i k).2 hk)
    rw [h3] at h4
    exact pos_of_mul_pos_left h4 (C.nn i k)
  choose a a0 ha using key
  refine ⟨a, fun k => (s (g k))⁻¹, a0, fun k => inv_pos.2 (s0 _), fun i k => ?_⟩
  have := ha i (g k)
  rw [hg] at this
  have hne := (s0 (g k)).ne'
  field_simp
  linarith

/-! ## The two tables -/
/-- first table: the folded prism over the square pyramid at an edge of the square -/
theorem tabA {M : ι → κ → ℝ} (hM : Rk 5 M) (e : Fin 7 → κ) (ρ0 ρ1 ρ2 ρ3 ρ4 : ι) (h0 : Row M e ρ0 {2, 0}) (h1 : Row M e ρ1 {2, 1}) (h2 : Row M e ρ2 {4, 5}) (h3 : Row M e ρ3 {4, 6})
    (h4 : Row M e ρ4 {3, 5, 0}) : ∃ l1 l2 : Fin 7 → ℝ, (∀ i, ∑ j, l1 j * M i (e j) = 0) ∧ (∀ i, ∑ j, l2 j * M i (e j) = 0) ∧
      (l1 0 = 0 ∧ l1 1 = 0 ∧ l1 2 = 0 ∧ l1 3 = 1 ∧ 0 < l1 4 ∧ l1 5 < 0 ∧ l1 6 < 0) ∧ (l2 0 < 0 ∧ l2 1 < 0 ∧ 0 < l2 2 ∧ l2 3 = 1 ∧ l2 4 = 0 ∧ l2 5 = 0 ∧ l2 6 = 0) := by
  have nrm : ∀ l : Fin 7 → ℝ, (∀ i, ∑ j, l j * M i (e j) = 0) → ∀ i, ∑ j, (l j / l 3) * M i (e j) = 0 := fun l hl i => by
    have : ∑ j, (l j / l 3) * M i (e j) = (∑ j, l j * M i (e j)) / l 3 := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hl, zero_div]
  obtain ⟨l, l0, l2, hl⟩ := rel7 hM e 2
  obtain ⟨p, p0, p4, hp⟩ := rel7 hM e 4
  have a0 : l 0 = 0 := (h0.pr (hl ρ0) 2 0 (by decide) (by decide) (by decide) (by decide)).2.1 l2
  have a1 : l 1 = 0 := (h1.pr (hl ρ1) 2 1 (by decide) (by decide) (by decide) (by decide)).2.1 l2
  have b5 : p 5 = 0 := (h2.pr (hp ρ2) 4 5 (by decide) (by decide) (by decide) (by decide)).2.1 p4
  have b6 : p 6 = 0 := (h3.pr (hp ρ3) 4 6 (by decide) (by decide) (by decide) (by decide)).2.1 p4
  have l3 : l 3 ≠ 0 := fun q => l0 (by
    have c5 := (h4.tri (hl ρ4) 3 5 (by decide) (by decide) (by decide) 0 a0 (by decide)).2.1 q
    have c4 := (h2.pr (hl ρ2) 5 4 (by decide) (by decide) (by decide) (by decide)).2.1 c5
    have c6 := (h3.pr (hl ρ3) 4 6 (by decide) (by decide) (by decide) (by decide)).2.1 c4
    funext j; fin_cases j; exacts [a0, a1, l2, q, c4, c5, c6])
  have p3 : p 3 ≠ 0 := fun q => p0 (by
    have c0 := (h4.tri (hp ρ4) 3 0 (by decide) (by decide) (by decide) 5 b5 (by decide)).2.1 q
    have c2 := (h0.pr (hp ρ0) 0 2 (by decide) (by decide) (by decide) (by decide)).2.1 c0
    have c1 := (h1.pr (hp ρ1) 2 1 (by decide) (by decide) (by decide) (by decide)).2.1 c2
    funext j; fin_cases j; exacts [c0, c1, c2, q, p4, b5, b6])
  have Hl := nrm l hl
  have Hp := nrm p hp
  have l31 : l 3 / l 3 = 1 := div_self l3
  have p31 : p 3 / p 3 = 1 := div_self p3
  have c5 := (h4.tri (Hl ρ4) 3 5 (by decide) (by decide) (by decide) 0 (by simp [a0]) (by decide)).2.2.1 (by rw [l31]; exact one_pos)
  have c4 := (h2.pr (Hl ρ2) 5 4 (by decide) (by decide) (by decide) (by decide)).2.2.2 c5
  have c6 := (h3.pr (Hl ρ3) 4 6 (by decide) (by decide) (by decide) (by decide)).2.2.1 c4
  have d0 := (h4.tri (Hp ρ4) 3 0 (by decide) (by decide) (by decide) 5 (by simp [b5]) (by decide)).2.2.1 (by rw [p31]; exact one_pos)
  have d2 := (h0.pr (Hp ρ0) 0 2 (by decide) (by decide) (by decide) (by decide)).2.2.2 d0
  have d1 := (h1.pr (Hp ρ1) 2 1 (by decide) (by decide) (by decide) (by decide)).2.2.1 d2
  exact ⟨_, _, Hl, Hp, ⟨by simp [a0], by simp [a1], by simp [l2], l31, c4, c5, c6⟩, d0, d1, d2, p31, by simp [p4], by simp [b5], by simp [b6]⟩

/-- second table: the folded prism over the triangular bipyramid at a facet -/
theorem tabB {M : ι → κ → ℝ} (hM : Rk 5 M) (e : Fin 7 → κ) (ρa ρ1 ρ2 ρp ρm : ι) (ha : Row M e ρa {3, 5, 2}) (h1 : Row M e ρ1 {3, 4}) (h2 : Row M e ρ2 {5, 6}) (hp : Row M e ρp {2, 0})
    (hm : Row M e ρm {2, 1}) : ∃ l1 l2 : Fin 7 → ℝ, (∀ i, ∑ j, l1 j * M i (e j) = 0) ∧ (∀ i, ∑ j, l2 j * M i (e j) = 0) ∧ l1 4 = l2 4 ∧
      (l1 0 = 0 ∧ l1 1 = 0 ∧ l1 2 = 0 ∧ l1 3 = 1 ∧ l1 4 < 0 ∧ l1 5 < 0 ∧ 0 < l1 6) ∧ (0 < l2 0 ∧ 0 < l2 1 ∧ l2 2 < 0 ∧ l2 3 = 1 ∧ l2 4 < 0 ∧ l2 5 = 0 ∧ l2 6 = 0) := by
  have nrm : ∀ l : Fin 7 → ℝ, (∀ i, ∑ j, l j * M i (e j) = 0) → ∀ i, ∑ j, (l j / l 3) * M i (e j) = 0 := fun l hl i => by
    have : ∑ j, (l j / l 3) * M i (e j) = (∑ j, l j * M i (e j)) / l 3 := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hl, zero_div]
  obtain ⟨l, l0, l2, hl⟩ := rel7 hM e 2
  obtain ⟨p, p0, p5, hq⟩ := rel7 hM e 5
  have a0 : l 0 = 0 := (hp.pr (hl ρp) 2 0 (by decide) (by decide) (by decide) (by decide)).2.1 l2
  have a1 : l 1 = 0 := (hm.pr (hl ρm) 2 1 (by decide) (by decide) (by decide) (by decide)).2.1 l2
  have b6 : p 6 = 0 := (h2.pr (hq ρ2) 5 6 (by decide) (by decide) (by decide) (by decide)).2.1 p5
  have l3 : l 3 ≠ 0 := fun q => l0 (by
    have c5 := (ha.tri (hl ρa) 3 5 (by decide) (by decide) (by decide) 2 l2 (by decide)).2.1 q
    have c4 := (h1.pr (hl ρ1) 3 4 (by decide) (by decide) (by decide) (by decide)).2.1 q
    have c6 := (h2.pr (hl ρ2) 5 6 (by decide) (by decide) (by decide) (by decide)).2.1 c5
    funext j; fin_cases j; exacts [a0, a1, l2, q, c4, c5, c6])
  have p3 : p 3 ≠ 0 := fun q => p0 (by
    have c2 := (ha.tri (hq ρa) 3 2 (by decide) (by decide) (by decide) 5 p5 (by decide)).2.1 q
    have c4 := (h1.pr (hq ρ1) 3 4 (by decide) (by decide) (by decide) (by decide)).2.1 q
    have c0 := (hp.pr (hq ρp) 2 0 (by decide) (by decide) (by decide) (by decide)).2.1 c2
    have c1 := (hm.pr (hq ρm) 2 1 (by decide) (by decide) (by decide) (by decide)).2.1 c2
    funext j; fin_cases j; exacts [c0, c1, c2, q, c4, p5, b6])
  have Hl := nrm l hl
  have Hp := nrm p hq
  have l31 : l 3 / l 3 = 1 := div_self l3
  have p31 : p 3 / p 3 = 1 := div_self p3
  have c5 := (ha.tri (Hl ρa) 3 5 (by decide) (by decide) (by decide) 2 (by simp [l2]) (by decide)).2.2.1 (by rw [l31]; exact one_pos)
  have c4 := h1.pr (Hl ρ1) 3 4 (by decide) (by decide) (by decide) (by decide)
  have c6 := (h2.pr (Hl ρ2) 5 6 (by decide) (by decide) (by decide) (by decide)).2.2.2 c5
  have d2 := (ha.tri (Hp ρa) 3 2 (by decide) (by decide) (by decide) 5 (by simp [p5]) (by decide)).2.2.1 (by rw [p31]; exact one_pos)
  have d4 := h1.pr (Hp ρ1) 3 4 (by decide) (by decide) (by decide) (by decide)
  have d0 := (hp.pr (Hp ρp) 2 0 (by decide) (by decide) (by decide) (by decide)).2.2.2 d2
  have d1 := (hm.pr (Hp ρm) 2 1 (by decide) (by decide) (by decide) (by decide)).2.2.2 d2
  have m4 := (h1 4).1 (by decide)
  refine ⟨_, _, Hl, Hp, ?_, ⟨by simp [a0], by simp [a1], by simp [l2], l31, c4.2.2.1 (by rw [l31]; exact one_pos), c5, c6⟩, d0, d1, d2, p31, d4.2.2.1 (by rw [p31]; exact one_pos), by simp [p5], by simp [b6]⟩
  have e1 := c4.1
  have e2 := d4.1
  rw [l31] at e1; rw [p31] at e2
  exact mul_right_cancel₀ m4.ne' (by linarith)

theorem scal {c l : ℝ} (h : (0 < c ∧ 0 < l) ∨ (c < 0 ∧ l < 0)) : ∃ s : ℝ, 0 < s ∧ c * s = l := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨l / c, div_pos b a, mul_div_cancel₀ _ a.ne'⟩
  · exact ⟨l / c, div_pos_of_neg_of_neg b a, mul_div_cancel₀ _ a.ne⟩

theorem Cfg.uniqA {x : ι → E} {y : κ → Dual ℝ E} [FiniteDimensional ℝ E] (C : Cfg x y) (hd : finrank ℝ E = 5) (e : Fin 7 → κ) (he : Function.Surjective e) (ρ0 ρ1 ρ2 ρ3 ρ4 : ι)
    (h0 : Row (sl x y) e ρ0 {2, 0}) (h1 : Row (sl x y) e ρ1 {2, 1}) (h2 : Row (sl x y) e ρ2 {4, 5}) (h3 : Row (sl x y) e ρ3 {4, 6}) (h4 : Row (sl x y) e ρ4 {3, 5, 0}) : Uniq 5 (sl x y) := by
  intro S' hr hs
  obtain ⟨c1, c2, r1, r2, ⟨a0, a1, a2, a3, a4, a5, a6⟩, b0, b1, b2, b3, b4, b5, b6⟩ := tabA (Rk.of_dual hd x y) e ρ0 ρ1 ρ2 ρ3 ρ4 h0 h1 h2 h3 h4
  obtain ⟨l1, l2, q1, q2, ⟨a0', a1', a2', a3', a4', a5', a6'⟩, b0', b1', b2', b3', b4', b5', b6'⟩ := tabA hr e ρ0 ρ1 ρ2 ρ3 ρ4 (h0.same hs) (h1.same hs) (h2.same hs) (h3.same hs) (h4.same hs)
  refine C.finish hd e he c1 c2 ⟨4, 2, a4.ne', b4, b2.ne', a2⟩ r1 r2 hs l1 l2 q1 q2 fun j => ?_
  fin_cases j
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨b0, b0'⟩); exact ⟨s, s0, by show c1 0 * s = l1 0; rw [a0, a0', zero_mul], s1⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨b1, b1'⟩); exact ⟨s, s0, by show c1 1 * s = l1 1; rw [a1, a1', zero_mul], s1⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inl ⟨b2, b2'⟩); exact ⟨s, s0, by show c1 2 * s = l1 2; rw [a2, a2', zero_mul], s1⟩
  · exact ⟨1, one_pos, by show c1 3 * 1 = l1 3; rw [a3, a3', one_mul], by show c2 3 * 1 = l2 3; rw [b3, b3', one_mul]⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inl ⟨a4, a4'⟩); exact ⟨s, s0, s1, by show c2 4 * s = l2 4; rw [b4, b4', zero_mul]⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨a5, a5'⟩); exact ⟨s, s0, s1, by show c2 5 * s = l2 5; rw [b5, b5', zero_mul]⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨a6, a6'⟩); exact ⟨s, s0, s1, by show c2 6 * s = l2 6; rw [b6, b6', zero_mul]⟩

theorem Cfg.uniqB {x : ι → E} {y : κ → Dual ℝ E} [FiniteDimensional ℝ E] (C : Cfg x y) (hd : finrank ℝ E = 5) (e : Fin 7 → κ) (he : Function.Surjective e) (ρa ρ1 ρ2 ρp ρm : ι)
    (ha : Row (sl x y) e ρa {3, 5, 2}) (h1 : Row (sl x y) e ρ1 {3, 4}) (h2 : Row (sl x y) e ρ2 {5, 6}) (hp : Row (sl x y) e ρp {2, 0}) (hm : Row (sl x y) e ρm {2, 1}) : Uniq 5 (sl x y) := by
  intro S' hr hs
  obtain ⟨c1, c2, r1, r2, u4, ⟨a0, a1, a2, a3, a4, a5, a6⟩, b0, b1, b2, b3, b4, b5, b6⟩ := tabB (Rk.of_dual hd x y) e ρa ρ1 ρ2 ρp ρm ha h1 h2 hp hm
  obtain ⟨l1, l2, q1, q2, u4', ⟨a0', a1', a2', a3', a4', a5', a6'⟩, b0', b1', b2', b3', b4', b5', b6'⟩ := tabB hr e ρa ρ1 ρ2 ρp ρm (ha.same hs) (h1.same hs) (h2.same hs) (hp.same hs) (hm.same hs)
  refine C.finish hd e he c1 c2 ⟨5, 2, a5.ne, b5, b2.ne, a2⟩ r1 r2 hs l1 l2 q1 q2 fun j => ?_
  fin_cases j
  · obtain ⟨s, s0, s1⟩ := scal (Or.inl ⟨b0, b0'⟩); exact ⟨s, s0, by show c1 0 * s = l1 0; rw [a0, a0', zero_mul], s1⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inl ⟨b1, b1'⟩); exact ⟨s, s0, by show c1 1 * s = l1 1; rw [a1, a1', zero_mul], s1⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨b2, b2'⟩); exact ⟨s, s0, by show c1 2 * s = l1 2; rw [a2, a2', zero_mul], s1⟩
  · exact ⟨1, one_pos, by show c1 3 * 1 = l1 3; rw [a3, a3', one_mul], by show c2 3 * 1 = l2 3; rw [b3, b3', one_mul]⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨a4, a4'⟩); exact ⟨s, s0, s1, by show c2 4 * s = l2 4; rw [← u4, ← u4', s1]⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inr ⟨a5, a5'⟩); exact ⟨s, s0, s1, by show c2 5 * s = l2 5; rw [b5, b5', zero_mul]⟩
  · obtain ⟨s, s0, s1⟩ := scal (Or.inl ⟨a6, a6'⟩); exact ⟨s, s0, s1, by show c2 6 * s = l2 6; rw [b6, b6', zero_mul]⟩

end

end PT4.M4

open Module

set_option linter.unusedSectionVars false

namespace PT4.M4

theorem inj5 {α : Type} (a b c d e : α) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  intro u v h
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact absurd h h1 | exact absurd h h2 | exact absurd h h3 | exact absurd h h4 | exact absurd h h5
    | exact absurd h h6 | exact absurd h h7 | exact absurd h h8 | exact absurd h h9 | exact absurd h h10
    | exact absurd h h1.symm | exact absurd h h2.symm | exact absurd h h3.symm | exact absurd h h4.symm | exact absurd h h5.symm
    | exact absurd h h6.symm | exact absurd h h7.symm | exact absurd h h8.symm | exact absurd h h9.symm | exact absurd h h10.symm

theorem surj5 {α : Type} [Fintype α] (f : Fin 5 → α) (hf : Function.Injective f) (h : Fintype.card α = 5) : Function.Surjective f :=
  ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [h]; rfl⟩).2

/-- a relation with values ≥ 0 has a positive and a negative term -/
theorem signs {α : Type} [Fintype α] (c w : α → ℝ) (hw : ∀ k, 0 ≤ w k) (h : ∑ k, c k * w k = 0) (k : α) (hk : c k ≠ 0) (hk' : w k ≠ 0) :
    ∃ p n, 0 < c p ∧ w p ≠ 0 ∧ c n < 0 ∧ w n ≠ 0 := by
  have h1 : ∃ p, 0 < c p ∧ w p ≠ 0 := by
    by_contra q; push Not at q
    have : ∀ k ∈ Finset.univ, c k * w k ≤ 0 := fun k _ => by
      rcases le_or_gt (c k) 0 with a | a
      · exact mul_nonpos_of_nonpos_of_nonneg a (hw k)
      · rw [q k a, mul_zero]
    exact (mul_ne_zero hk hk') ((Finset.sum_eq_zero_iff_of_nonpos this).1 h k (Finset.mem_univ _))
  have h2 : ∃ p, c p < 0 ∧ w p ≠ 0 := by
    by_contra q; push Not at q
    have : ∀ k ∈ Finset.univ, 0 ≤ c k * w k := fun k _ => by
      rcases le_or_gt 0 (c k) with a | a
      · exact mul_nonneg a (hw k)
      · rw [q k a, mul_zero]
    exact (mul_ne_zero hk hk') ((Finset.sum_eq_zero_iff_of_nonneg this).1 h k (Finset.mem_univ _))
  obtain ⟨p, p1, p2⟩ := h1
  obtain ⟨n, n1, n2⟩ := h2
  exact ⟨p, n, p1, p2, n1, n2⟩

section

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E}

theorem Cfg.kill (C : Cfg x y) (z : E) (h : ∀ k, y k z = 0) : z = 0 := by
  have h2 : ∀ f : Dual ℝ E, f z = 0 := fun f => by
    have : f ∈ Submodule.span ℝ (Set.range y) := by rw [C.spand]; trivial
    induction this using Submodule.span_induction with
    | mem f hf => obtain ⟨k, rfl⟩ := hf; exact h k
    | zero => rfl
    | add f g _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul c f _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℝ z).1 h2

/-- one more form than the dimension: one relation -/
theorem Cfg.rel (hd : finrank ℝ E + 1 = Fintype.card κ) (y : κ → Dual ℝ E) : ∃ c : κ → ℝ, c ≠ 0 ∧ ∑ k, c k • y k = 0 := by
  let Φ : (κ → ℝ) →ₗ[ℝ] Dual ℝ E := ∑ k, LinearMap.smulRight (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k) (y k)
  have hk : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card]; omega)
  obtain ⟨l, hl, l0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h1 : Φ l = 0 := hl
  exact ⟨l, l0, by simpa [Φ] using h1⟩

theorem Cfg.values (C : Cfg x y) (hd : finrank ℝ E + 1 = Fintype.card κ) {c : κ → ℝ} (c0 : c ≠ 0) (hc : ∑ k, c k • y k = 0) (w : κ → ℝ) (hw : ∑ k, c k * w k = 0) :
    ∃ z, ∀ k, y k z = w k := by
  classical
  let D : E →ₗ[ℝ] (κ → ℝ) := LinearMap.pi y
  let Φ : (κ → ℝ) →ₗ[ℝ] ℝ := ∑ j, c j • LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j
  have hΦ : ∀ w, Φ w = ∑ j, c j * w j := fun w => by simp [Φ]
  have Dinj : LinearMap.ker D = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun z hz => C.kill z fun k => congrFun hz k
  have Φsurj : LinearMap.range Φ = ⊤ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 c0
    rw [LinearMap.range_eq_top]
    intro u
    refine ⟨Pi.single a (u / c a), ?_⟩
    rw [hΦ]
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_div_cancel₀ _ ha
  have hle : LinearMap.range D ≤ LinearMap.ker Φ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, hΦ]
    have := LinearMap.congr_fun hc z
    exact (by simpa using this : ∑ j, c j * y j z = 0)
  have heq : LinearMap.range D = LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker D
    have h2 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Dinj, finrank_bot] at h1
    rw [Φsurj, finrank_top, finrank_fintype_fun_eq_card] at h2
    simp at h2
    omega
  have : w ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, hΦ, hw]
  rw [← heq] at this
  obtain ⟨z, hz⟩ := this
  exact ⟨z, fun k => congrFun hz k⟩

/-- a vector on which all forms are ≥ 0 has a vertex with at least its zeros -/
theorem Cfg.vsub (C : Cfg x y) (z : E) (hz : ∀ k, 0 ≤ y k z) (z0 : z ≠ 0) : ∃ i, ∀ k, y k z = 0 → y k (x i) = 0 :=
  C.swap.sub (Dual.eval ℝ E z) hz fun e => z0 (C.kill z fun k => LinearMap.congr_fun e (y k))

theorem Cfg.relx {c : κ → ℝ} (hc : ∑ k, c k • y k = 0) (z : E) : ∑ k, c k * y k z = 0 := by
  have := LinearMap.congr_fun hc z
  simpa using this

variable (C : Cfg x y) (hd : finrank ℝ E + 1 = Fintype.card κ) {c : κ → ℝ} (c0 : c ≠ 0) (hc : ∑ k, c k • y k = 0)

include C hd c0 hc

theorem Cfg.pair (p n : κ) (hp : 0 < c p) (hn : c n < 0) : ∃ i, ∀ k, y k (x i) = 0 ↔ k ≠ p ∧ k ≠ n := by
  classical
  have pn : p ≠ n := fun e => by rw [e] at hp; linarith
  let w : κ → ℝ := fun k => if k = p then -c n else if k = n then c p else 0
  have wp : w p = -c n := ite_eq_left rfl
  have wn : w n = c p := by show (if n = p then _ else _) = _; rw [ite_eq_right pn.symm, ite_eq_left rfl]
  have w0 : ∀ k, k ≠ p → k ≠ n → w k = 0 := fun k h1 h2 => by show (if k = p then _ else _) = _; rw [ite_eq_right h1, ite_eq_right h2]
  obtain ⟨z, hz⟩ := C.values hd c0 hc w (by
    rw [Finset.sum_eq_add (s := Finset.univ) (f := fun k => c k * w k) p n pn (fun k _ hk => by rw [w0 k hk.1 hk.2, mul_zero]) (fun q => absurd (Finset.mem_univ _) q) fun q => absurd (Finset.mem_univ _) q, wp, wn]
    ring)
  obtain ⟨i, hi⟩ := C.vsub z (fun k => by
    rw [hz]
    by_cases h1 : k = p
    · rw [h1, wp]; linarith
    · by_cases h2 : k = n
      · rw [h2, wn]; exact hp.le
      · rw [w0 k h1 h2]) fun e => by have := hz n; rw [e, map_zero, wn] at this; linarith
  have hi' : ∀ k, k ≠ p → k ≠ n → y k (x i) = 0 := fun k h1 h2 => hi k (by rw [hz, w0 k h1 h2])
  have h2 : c p * y p (x i) + c n * y n (x i) = 0 := by
    rw [← Cfg.relx hc (x i)]
    exact (Finset.sum_eq_add (s := Finset.univ) (f := fun k => c k * y k (x i)) p n pn (fun k _ hk => by rw [hi' k hk.1 hk.2, mul_zero]) (fun q => absurd (Finset.mem_univ _) q) fun q => absurd (Finset.mem_univ _) q).symm
  have hpn : ¬ (y p (x i) = 0 ∧ y n (x i) = 0) := fun ⟨a, b⟩ => C.ned i (C.kill _ fun k => by
    by_cases h1 : k = p
    · rw [h1, a]
    · by_cases h2 : k = n
      · rw [h2, b]
      · exact hi' k h1 h2)
  refine ⟨i, fun k => ⟨fun h => ⟨fun e => ?_, fun e => ?_⟩, fun h => hi' k h.1 h.2⟩⟩
  · rw [e] at h; rw [h, mul_zero, zero_add] at h2; exact hpn ⟨h, (mul_eq_zero.1 h2).resolve_left hn.ne⟩
  · rw [e] at h; rw [h, mul_zero, add_zero] at h2; exact hpn ⟨(mul_eq_zero.1 h2).resolve_left hp.ne', h⟩

theorem Cfg.apex (z : κ) (h0 : c z = 0) : ∃ i, ∀ k, y k (x i) = 0 ↔ k ≠ z := by
  classical
  obtain ⟨v, hv⟩ := C.values hd c0 hc (Pi.single z 1) (by simp [Pi.single_apply, h0])
  obtain ⟨i, hi⟩ := C.vsub v (fun k => by rw [hv, Pi.single_apply]; split_ifs <;> norm_num) fun e => by have := hv z; rw [e, map_zero, Pi.single_eq_same] at this; norm_num at this
  have hi' : ∀ k, k ≠ z → y k (x i) = 0 := fun k h => hi k (by rw [hv, Pi.single_eq_of_ne h])
  exact ⟨i, fun k => ⟨fun h e => C.ned i (C.kill _ fun k' => by
    by_cases h1 : k' = z
    · rw [h1, ← e]; exact h
    · exact hi' k' h1), hi' k⟩⟩

/-- each vertex is one of these -/
theorem Cfg.cls (i : ι) : (∃ z, c z = 0 ∧ ∀ k, y k (x i) = 0 ↔ k ≠ z) ∨ ∃ p n, 0 < c p ∧ c n < 0 ∧ ∀ k, y k (x i) = 0 ↔ k ≠ p ∧ k ≠ n := by
  by_cases h : ∃ z, c z = 0 ∧ y z (x i) ≠ 0
  · obtain ⟨z, h1, h2⟩ := h
    obtain ⟨j, hj⟩ := C.apex hd c0 hc z h1
    have : i = j := C.irrd i j fun k hk => (hj k).2 fun e => h2 (by rw [← e]; exact hk)
    exact Or.inl ⟨z, h1, by rw [this]; exact hj⟩
  · push Not at h
    obtain ⟨k, hk⟩ : ∃ k, y k (x i) ≠ 0 := by
      by_contra w; push Not at w; exact C.ned i (C.kill _ w)
    obtain ⟨p, n, p1, p2, n1, n2⟩ := signs c (fun k => y k (x i)) (fun k => C.nn i k) (Cfg.relx hc _) k (fun e => hk (h k e)) hk
    obtain ⟨j, hj⟩ := C.pair hd c0 hc p n p1 n1
    have : i = j := C.irrd i j fun k hk => (hj k).2 ⟨fun e => p2 (by rw [← e]; exact hk), fun e => n2 (by rw [← e]; exact hk)⟩
    exact Or.inr ⟨p, n, p1, n1, by rw [this]; exact hj⟩

theorem Cfg.pn : (∃ p, 0 < c p) ∧ ∃ n, c n < 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 c0
  obtain ⟨i, hi⟩ : ∃ i, y a (x i) ≠ 0 := by
    by_contra w; push Not at w; exact C.ne a (C.zero _ _ w)
  obtain ⟨p, n, p1, -, n1, -⟩ := signs c (fun k => y k (x i)) (fun k => C.nn i k) (Cfg.relx hc _) a ha hi
  exact ⟨⟨p, p1⟩, n, n1⟩

theorem Cfg.two' (p : κ) (hp : 0 < c p) : ∃ p', p' ≠ p ∧ 0 < c p' := by
  by_contra w; push Not at w
  obtain ⟨-, n, hn⟩ := C.pn hd c0 hc
  have : p = n := C.irr p n fun i hi => by
    by_contra hne
    obtain ⟨p', -, p1, p2, -, -⟩ := signs c (fun k => y k (x i)) (fun k => C.nn i k) (Cfg.relx hc _) n hn.ne hne
    exact absurd (w p' fun e => p2 (by rw [e]; exact hi)) (not_le.2 p1)
  rw [this] at hp; linarith

end

end PT4.M4

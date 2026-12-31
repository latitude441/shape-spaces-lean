/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.EveryDimension
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Corollary 1.3 and a part of the proof of Corollary 1.2.

proj_aff. The image of the vertex set spans R^d, so T is bijective, and (t, x) -> (t, T(x) for t = 1, extended linearly) is a linear bijection that takes (1, w_a) to (1, w_(s(a))).
cor_k. Let G act trivially on S = the points 0, .., k-1 of the line. No element is a reflection, so condition (1.1) holds, and Theorem D without marked faces gives a polytope with k classes.
cor_even. Let S be the set of the pairs (i, e), i = 0, .., j-1 and e = 1 or -1, and let g take (i, e) to (i, det(g) e). A reflection has the determinant -1, so it fixes no point of S. The set S has 2j points.
In both cases S is a finite set of rational points, so it is a basic set and all maps on it are basic.

=== STATEMENTS
* cor_k : Let d >= 4, let G be a finite group of linear isometries of R^d without a reflection, and k >= 1. For each N there is a d-polytope with more than N vertices, with exactly k classes with names and with a group of automorphisms isomorphic to G.
* cor_even : Let d >= 4, let G be any finite group of linear isometries of R^d, and j >= 1. For each N there is a d-polytope with more than N vertices, with exactly 2j classes with names and with a group of automorphisms isomorphic to G.
* proj_aff : An affine map that takes the vertices w_a of a polytope to the vertices w_(s(a)), for a permutation s of the names, is a projective map from the polytope to itself with the permutation s.
-/

/-! # Symmetry exact classes: affine maps

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G

namespace PT4.Syd

open PU6 (IsPolytope IsCombIso IsProjIso IsFace)

/-- two affine maps that agree on a spanning set are equal -/
theorem aff_eq {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {A B : E →ᵃ[ℝ] F} {X : Set E} (hX : affineSpan ℝ X = ⊤) (h : ∀ x ∈ X, A x = B x) (x : E) : A x = B x := by
  let Q : AffineSubspace ℝ E :=
    { carrier := {x | A x = B x}
      smul_vsub_vadd_mem' := fun c p1 p2 p3 h1 h2 h3 => by
        change A p1 = B p1 at h1; change A p2 = B p2 at h2; change A p3 = B p3 at h3
        show A (c • (p1 -ᵥ p2) +ᵥ p3) = B (c • (p1 -ᵥ p2) +ᵥ p3)
        rw [AffineMap.map_vadd, AffineMap.map_vadd, map_smul, map_smul, AffineMap.linearMap_vsub, AffineMap.linearMap_vsub, h1, h2, h3] }
  have : (⊤ : AffineSubspace ℝ E) ≤ Q := by rw [← hX]; exact affineSpan_le.2 h
  exact this (AffineSubspace.mem_top ℝ E x)

/-- an affine map that permutes the vertices is a projective map of the polytope to itself -/
theorem proj_aff {V : Type} {d : ℕ} {w : V → Fin d → ℝ} (hw : IsPolytope w) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (σ : Equiv.Perm V) (h : ∀ a, T (w a) = w (σ a)) : IsProjIso w w σ := by
  have im : T '' Set.range w = Set.range w := by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨σ a, (h a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨w (σ.symm a), ⟨_, rfl⟩, by rw [h, σ.apply_symm_apply]⟩
  have su : Function.Surjective T := fun x => by
    have a := AffineSubspace.map_span T (Set.range w)
    rw [im, hw.1] at a
    have : x ∈ (⊤ : AffineSubspace ℝ (Fin d → ℝ)).map T := by rw [a]; exact AffineSubspace.mem_top _ _ _
    obtain ⟨y, -, hy⟩ := this
    exact ⟨y, hy⟩
  have il : Function.Injective T.linear := LinearMap.injective_iff_surjective.2 (T.linear_surjective_iff.2 su)
  let M : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := (LinearMap.fst ℝ ℝ _).prod (T.linear.comp (LinearMap.snd ℝ ℝ _) + (LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight (T 0))
  have hM : ∀ t x, M (t, x) = (t, T.linear x + t • T 0) := fun t x => rfl
  have iM : Function.Injective M := (injective_iff_map_eq_zero M).2 fun ⟨t, x⟩ hx => by
    rw [hM] at hx
    have t0 : t = 0 := congrArg Prod.fst hx
    have x0 := congrArg Prod.snd hx
    subst t0
    simp only [zero_smul, add_zero] at x0
    exact Prod.ext rfl (il (x0.trans (map_zero T.linear).symm))
  refine ⟨LinearEquiv.ofInjectiveEndo M iM, fun _ => 1, fun a => ⟨one_pos, ?_⟩⟩
  show M (1, w a) = _
  rw [hM, one_smul, one_smul, ← h]
  refine Prod.ext rfl ?_
  have := T.map_vadd 0 (w a)
  simp only [vadd_eq_add, add_zero] at this
  exact this.symm

/-! ## The Corollary -/
/-- a d-polytope with more than N vertices, exactly k classes, and G as the group of all automorphisms -/
def KCl (G : Type) [Group G] (d N k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (_ : G ≃* PT4.Grp.combAut v), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k

def Sk (k : ℕ) : Set (Unit → ℝ) := {x | ∏ i ∈ Finset.range k, (x () - i) = 0}

theorem Sk_card (k : ℕ) : Nat.card (Sk k) = k := by
  have e : Fin k ≃ Sk k := Equiv.ofBijective (fun i => ⟨fun _ => (i.val : ℝ), Finset.prod_eq_zero (Finset.mem_range.2 i.2) (sub_self _)⟩) ⟨fun a b h => by
      have := congrFun (congrArg Subtype.val h) ()
      exact Fin.ext (Nat.cast_injective (R := ℝ) this), fun x => by
      obtain ⟨i, hi, h⟩ := Finset.prod_eq_zero_iff.1 (x.2 : ∏ i ∈ Finset.range k, (x.1 () - i) = 0)
      exact ⟨⟨i, Finset.mem_range.1 hi⟩, Subtype.ext (funext fun _ => (sub_eq_zero.1 h).symm)⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem cor_k {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (hm : ∀ g, ¬ IsMirror (ρ g)) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) : KCl G d N k := by
  classical
  let act : MulAction G (Sk k) := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have b0 : Basic (Sk k) := ⟨{∏ i ∈ Finset.range k, (MvPolynomial.X () - (i : MvPolynomial Unit ℚ))}, ∅, by ext x; simp [Sk, map_prod]⟩
  obtain ⟨V, fV, v, s, Θ, h1, h2, -⟩ := sym_all d hd G ρ hρ Unit (Sk k) b0 ⟨fun _ => 0, Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp)⟩ (fun g => ⟨continuous_subtype_val, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const,
      {∏ i ∈ Finset.range k, (MvPolynomial.X (.inl ()) - (i : MvPolynomial (Unit ⊕ (PEmpty ⊕ Unit)) ℚ)), MvPolynomial.X (.inr (.inr ())) - MvPolynomial.X (.inl ())}, ∅, by
        ext z
        simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.notMem_empty, false_imp_iff, implies_true, and_true, map_sub, map_prod, map_natCast, MvPolynomial.aeval_X]
        constructor
        · rintro ⟨y, rfl⟩; exact ⟨y.2, sub_self _⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun _ => z (.inl ()), h1⟩, funext fun q => ?_⟩
          rcases q with q | q | q
          · rfl
          · exact q.elim
          · exact (sub_eq_zero.1 h2).symm⟩) (fun g h => absurd h (hm g)) N
  exact ⟨V, fV, v, s, h1, h2, (Nat.card_congr Θ.toEquiv).trans (Sk_card k)⟩

/-- the determinant of g -/
noncomputable def chi {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (g : G) : ℝ := LinearMap.det ((ρ g).toLinearEquiv : Ed d →ₗ[ℝ] Ed d)

theorem chi_mul {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (g h : G) : chi ρ (g * h) = chi ρ g * chi ρ h := by
  unfold chi; rw [← LinearMap.det_comp, map_mul]; rfl

theorem chi_one {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) : chi ρ 1 = 1 := by
  unfold chi; rw [map_one]; exact LinearMap.det_id

theorem chi_pm {G : Type} [Group G] [Finite G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (g : G) : chi ρ g = 1 ∨ chi ρ g = -1 := by
  let χ : G →* ℝ := { toFun := chi ρ, map_one' := chi_one ρ, map_mul' := chi_mul ρ }
  have a : chi ρ g ^ Nat.card G = 1 := by
    have : χ g ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
    exact this
  have b : |chi ρ g| = 1 := by
    have : |chi ρ g| ^ Nat.card G = 1 := by rw [← abs_pow, a, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) Nat.card_pos.ne').1 this
  exact (abs_eq zero_le_one).1 b

theorem chi_mir {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) {g : G} (h : IsMirror (ρ g)) : chi ρ g = -1 := by
  obtain ⟨v, v0, hv⟩ := h
  unfold chi; rw [hv, Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton v0, pow_one]

def Se (j : ℕ) : Set (Bool → ℝ) := {x | ∏ i ∈ Finset.range j, (x false - i) = 0 ∧ x true ^ 2 = 1}

theorem Se_card (j : ℕ) : Nat.card (Se j) = 2 * j := by
  have e : Fin j × Bool ≃ Se j := Equiv.ofBijective (fun i => ⟨fun b => if b then (if i.2 then 1 else -1) else (i.1.val : ℝ), Finset.prod_eq_zero (Finset.mem_range.2 i.1.2) (by simp), by rcases i with ⟨i, _ | _⟩ <;> simp⟩) ⟨fun a b h => by
      have h0 := congrFun (congrArg Subtype.val h) false
      have h1 := congrFun (congrArg Subtype.val h) true
      obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
      simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
      refine Prod.ext (Fin.ext (Nat.cast_injective (R := ℝ) h0)) ?_
      cases a' <;> cases b' <;> first | rfl | (exfalso; simp at h1; linarith), fun x => by
      obtain ⟨i, hi, h⟩ := Finset.prod_eq_zero_iff.1 (x.2.1 : ∏ i ∈ Finset.range j, (x.1 false - i) = 0)
      rcases mul_self_eq_one_iff.1 ((sq (x.1 true)).symm.trans x.2.2) with t | t
      · exact ⟨(⟨i, Finset.mem_range.1 hi⟩, true), Subtype.ext (funext fun b => by cases b; exacts [(sub_eq_zero.1 h).symm, t.symm])⟩
      · exact ⟨(⟨i, Finset.mem_range.1 hi⟩, false), Subtype.ext (funext fun b => by cases b; exacts [(sub_eq_zero.1 h).symm, t.symm])⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem cor_even {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) {j : ℕ} (hj : 1 ≤ j) (N : ℕ) : KCl G d N (2 * j) := by
  classical
  have c2 : ∀ g, chi ρ g ^ 2 = 1 := fun g => by rcases chi_pm ρ g with h | h <;> rw [h] <;> norm_num
  let act : MulAction G (Se j) :=
    { smul := fun g y => ⟨fun b => if b then chi ρ g * y.1 true else y.1 false, y.2.1, by show (chi ρ g * y.1 true) ^ 2 = 1; rw [mul_pow, c2, y.2.2, one_mul]⟩
      one_smul := fun y => Subtype.ext (funext fun b => by
        cases b
        · rfl
        · show chi ρ 1 * y.1 true = _; rw [chi_one, one_mul])
      mul_smul := fun g h y => Subtype.ext (funext fun b => by
        cases b
        · rfl
        · show chi ρ (g * h) * y.1 true = chi ρ g * (chi ρ h * y.1 true); rw [chi_mul, mul_assoc]) }
  have at1 : ∀ (g : G) (y : Se j), (g • y).1 true = chi ρ g * y.1 true := fun _ _ => rfl
  have at0 : ∀ (g : G) (y : Se j), (g • y).1 false = y.1 false := fun _ _ => rfl
  have b0 : Basic (Se j) := ⟨{∏ i ∈ Finset.range j, (MvPolynomial.X false - (i : MvPolynomial Bool ℚ)), MvPolynomial.X true ^ 2 - 1}, ∅, by ext x; simp [Se, map_prod, sub_eq_zero]⟩
  obtain ⟨V, fV, v, s, Θ, h1, h2, -⟩ := sym_all d hd G ρ hρ Bool (Se j) b0 ⟨fun b => if b then 1 else 0, Finset.prod_eq_zero (Finset.mem_range.2 hj) (by simp), by simp⟩ (fun g => by
      obtain ⟨c, hc⟩ : ∃ c : ℚ, (c : ℝ) = chi ρ g := by
        rcases chi_pm ρ g with h | h
        · exact ⟨1, by rw [h]; norm_num⟩
        · exact ⟨-1, by rw [h]; norm_num⟩
      refine ⟨continuous_pi fun b => ?_, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const,
        {∏ i ∈ Finset.range j, (MvPolynomial.X (.inl false) - (i : MvPolynomial (Bool ⊕ (PEmpty ⊕ Bool)) ℚ)), MvPolynomial.X (.inl true) ^ 2 - 1, MvPolynomial.X (.inr (.inr false)) - MvPolynomial.X (.inl false), MvPolynomial.X (.inr (.inr true)) - MvPolynomial.C c * MvPolynomial.X (.inl true)}, ∅, ?_⟩
      · cases b
        · show Continuous fun y : Se j => y.1 false
          exact (continuous_apply false).comp continuous_subtype_val
        · show Continuous fun y : Se j => chi ρ g * y.1 true
          exact continuous_const.mul ((continuous_apply true).comp continuous_subtype_val)
      · ext z
        simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.notMem_empty, false_imp_iff, implies_true, and_true, map_sub, map_mul, map_pow, map_one, map_prod, map_natCast, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y.2.1, sub_eq_zero.2 y.2.2, sub_eq_zero.2 (at0 g y), sub_eq_zero.2 ((at1 g y).trans (by rw [← hc]; rfl))⟩
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨⟨fun b => z (.inl b), h1, sub_eq_zero.1 h2⟩, funext fun q => ?_⟩
          rcases q with q | q | q
          · rfl
          · exact q.elim
          · cases q
            · exact (sub_eq_zero.1 h3).symm
            · exact ((at1 g _).trans (by rw [← hc]; rfl)).trans (sub_eq_zero.1 h4).symm) (fun g h y e => by
      have := (at1 g y).symm.trans (congrFun (congrArg Subtype.val e) true)
      rw [chi_mir ρ h] at this
      have t : y.1 true = 0 := by linarith
      have := y.2.2
      rw [t] at this; norm_num at this) N
  exact ⟨V, fV, v, s, h1, h2, (Nat.card_congr Θ.toEquiv).trans (Se_card j)⟩

end PT4.Syd

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Statement
public import Library.MirrorCompact.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the sentence that condition (1.1) is needed, for d = 4. Written from the Lean proof.

met. Let G be the group with the elements 1 and -1. Let -1 act on R^d as the orthogonal reflection in the hyperplane orthogonal to one vector, and on S = the points 1 and -1 of the line by the sign. Then the reflection fixes no point of S. The set S is given by y^2 = 1, and the maps are polynomial.
needed_geo. Let S be one point and G as before. If realizations W(y) as in Theorem D existed, the reflection would take the vertex set of the one realization W(y) to itself. The space of the classes is homeomorphic to S, so it is one point and it is compact. By the theorem on 4-polytopes with a mirror and a compact space of classes there are at most 9 vertices. needed follows, because the conclusion of Theorem D contains such W.

=== STATEMENTS
* met : For each d >= 1 there are a finite group G of linear isometries of R^d and a non-empty basic set S in the line on which G acts by basic maps such that no reflection in G fixes a point of S and G has a reflection.
* needed_geo : For d = 4 there are a finite group G of linear isometries and a non-empty basic set S in the line on which G acts by basic maps such that no 4-polytope with more than 9 vertices, no permutations s(g) of its names and no homeomorphism from the space of its classes to S have continuous realizations W(y), one in the class of each y, such that g takes the vertex a of W(y) to the vertex s(g)(a) of W(gy).
* needed : For d = 4 there are G and S as in needed_geo for which the conclusion of Theorem D without marked faces is false for N = 9.
-/

/-! # Symmetry exact any dim: witness

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G

namespace PT4.Syd

open PU6 (IsPolytope IsCombIso IsProjIso)

theorem ne_neg {d : ℕ} {x : Ed d} (h : x ≠ 0) (e : x = -x) : False := by
  have h1 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [e]; exact add_neg_cancel x
  exact h ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

theorem refl_neg {d : ℕ} (x : Ed d) : (Submodule.span ℝ {x})ᗮ.reflection x = -x := Submodule.reflection_orthogonalComplement_singleton_eq_neg x

/-- {1, -1} with the involution r -/
noncomputable def rhW {d : ℕ} (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) : ℤˣ →* (Ed d ≃ₗᵢ[ℝ] Ed d) where
  toFun u := if u = 1 then 1 else r
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · rw [show (-1 : ℤˣ) * -1 = 1 from by decide, if_pos rfl, if_neg (by decide), rr]

theorem rhW_neg {d : ℕ} (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) : rhW r rr (-1) = r := by
  show (if (-1 : ℤˣ) = 1 then 1 else r) = r
  exact if_neg (by decide)

def SW : Set (Unit → ℝ) := {x | x () ^ 2 = 1}

theorem usq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

noncomputable instance actW : MulAction ℤˣ SW where
  smul u x := ⟨fun _ => ((u : ℤ) : ℝ) * x.1 (), by show (_ * _) ^ 2 = 1; rw [mul_pow, usq, one_mul]; exact x.2⟩
  one_smul x := Subtype.ext (funext fun _ => by show (((1 : ℤˣ) : ℤ) : ℝ) * x.1 () = _; simp)
  mul_smul g h x := Subtype.ext (funext fun _ => by
    show (((g * h : ℤˣ) : ℤ) : ℝ) * x.1 () = ((g : ℤ) : ℝ) * (((h : ℤ) : ℝ) * x.1 ()); push_cast; ring)

theorem actW_val (u : ℤˣ) (x : SW) (j : Unit) : (u • x : SW).1 j = ((u : ℤ) : ℝ) * x.1 () := rfl

theorem SW_basic : PT4.G.Basic SW := by
  refine ⟨{MvPolynomial.X () ^ 2 - 1}, ∅, ?_⟩
  ext x; simp [SW, sub_eq_zero]

theorem actW_basic (u : ℤˣ) : PT4.Equi.BasicMap (S := SW) fun y => ((u • y : SW) : Unit → ℝ) := by
  refine ⟨?_, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩
  · exact continuous_pi fun j => continuous_const.mul ((continuous_apply ()).comp continuous_subtype_val)
  · refine ⟨{MvPolynomial.X (.inl ()) ^ 2 - 1, MvPolynomial.X (.inr (.inr ())) - MvPolynomial.C ((u : ℤ) : ℚ) * MvPolynomial.X (.inl ())}, ∅, ?_⟩
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.notMem_empty, false_imp_iff, implies_true, and_true, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨sub_eq_zero.2 y.2, ?_⟩
      simp [actW_val]
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun _ => z (.inl ()), sub_eq_zero.1 h1⟩, funext fun q => ?_⟩
      rcases q with q | q | q
      · rfl
      · exact q.elim
      · have := sub_eq_zero.1 h2
        simpa [actW_val] using this.symm

theorem actW_move (y : SW) : (-1 : ℤˣ) • y ≠ y := fun hy => by
  have h1 := congrFun (congrArg Subtype.val hy) ()
  rw [actW_val] at h1
  have h2 : y.1 () ^ 2 = 1 := y.2
  have h3 : y.1 () = 0 := by push_cast at h1; linarith
  rw [h3] at h2; norm_num at h2

theorem rhW_inj {d : ℕ} (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) (r1 : r ≠ 1) : Function.Injective (rhW r rr) := fun a b h => by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · rfl
  · exact (r1 ((rhW_neg r rr).symm.trans (h.symm.trans (map_one _)))).elim
  · exact (r1 ((rhW_neg r rr).symm.trans (h.trans (map_one _)))).elim
  · rfl

theorem sq_one {d : ℕ} {r : Ed d ≃ₗᵢ[ℝ] Ed d} (h : ∀ x, r (r x) = x) : r * r = 1 := LinearIsometryEquiv.ext h

theorem not_one {d : ℕ} {r : Ed d ≃ₗᵢ[ℝ] Ed d} {e : Ed d} (e0 : e ≠ 0) (h : r e = -e) : r ≠ 1 := by
  rintro rfl; exact ne_neg e0 h

theorem mir_ex (d : ℕ) (hd : 1 ≤ d) : ∃ r : Ed d ≃ₗᵢ[ℝ] Ed d, IsMirror r ∧ r * r = 1 ∧ r ≠ 1 := by
  obtain ⟨e, e0⟩ : ∃ e : Ed d, e ≠ 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact ⟨WithLp.toLp 2 fun _ => 1, fun h => one_ne_zero (congrFun (congrArg WithLp.ofLp h) 0 : (1 : ℝ) = 0)⟩
  refine ⟨(Submodule.span ℝ {e})ᗮ.reflection, ⟨e, e0, rfl⟩, sq_one fun x => Submodule.reflection_reflection _ x, not_one e0 (refl_neg e)⟩

theorem rhW_nofix {d : ℕ} (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) (u : ℤˣ) (hu : IsMirror (rhW r rr u)) (y : SW) : u • y ≠ y := by
  obtain ⟨n, n0, hn⟩ := hu
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h1 := refl_neg n
    rw [← hn, map_one] at h1
    exact (ne_neg n0 h1).elim
  · exact actW_move y

/-- THE HYPOTHESES CAN BE MET by a group with a reflection, for each d >= 1 -/
theorem met (d : ℕ) (hd : 1 ≤ d) : ∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (S : Set (Unit → ℝ)) (_ : MulAction G S),
    Function.Injective ρ ∧ Basic S ∧ S.Nonempty ∧ (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : Unit → ℝ)) ∧ NoFix ρ S ∧ ∃ g, IsMirror (ρ g) := by
  obtain ⟨r, m, rr, r1⟩ := mir_ex d hd
  exact ⟨ℤˣ, inferInstance, inferInstance, rhW r rr, SW, actW, rhW_inj r rr r1, SW_basic, ⟨fun _ => 1, one_pow 2⟩, actW_basic, rhW_nofix r rr, -1, by rw [rhW_neg]; exact m⟩

/-- THE CONDITION ON THE REFLECTIONS CANNOT BE LEFT OUT at d = 4: the realizations that the isometries permute do not exist for more than 9 vertices, for any permutations s g of the names -/
theorem needed_geo : ∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (Ed 4 ≃ₗᵢ[ℝ] Ed 4)) (S : Set (Unit → ℝ)) (_ : MulAction G S),
    Function.Injective ρ ∧ Basic S ∧ S.Nonempty ∧ (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : Unit → ℝ)) ∧
    ¬ ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : G → Equiv.Perm V) (Θ : Cls v ≃ₜ S), 9 < Fintype.card V ∧ IsPolytope v ∧ Geo ρ S v s Θ := by
  classical
  obtain ⟨G, iG, fG, ρ, S0, act0, hi, -, -, -, -, g, hg⟩ := met 4 (by omega)
  let S : Set (Unit → ℝ) := {x | x () = 0}
  let act : MulAction G S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have sS : ∀ x y : S, x = y := fun x y => Subtype.ext (funext fun _ => (x.2 : x.1 () = 0).trans (y.2 : y.1 () = 0).symm)
  have b0 : Basic S := ⟨{MvPolynomial.X ()}, ∅, by ext x; simp [S]⟩
  refine ⟨G, iG, fG, ρ, S, act, hi, b0, ⟨fun _ => 0, rfl⟩, fun u => ⟨continuous_subtype_val, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩, ?_⟩
  · refine ⟨{MvPolynomial.X (.inl ()), MvPolynomial.X (.inr (.inr ()))}, ∅, ?_⟩
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.notMem_empty, false_imp_iff, implies_true, and_true, MvPolynomial.aeval_X]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y.2, y.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun _ => z (.inl ()), h1⟩, funext fun q => ?_⟩
      rcases q with q | q | q
      · rfl
      · exact q.elim
      · exact h1.trans h2.symm
  · rintro ⟨V, fV, v, s, Θ, h1, h2, W, -, -, h8⟩
    obtain ⟨x, hx, hr⟩ := hg
    let y : S := ⟨fun _ => 0, rfl⟩
    let T1 : Ed 4 ≃ₗ[ℝ] (Fin 4 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
    let R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := T1.toLinearMap ∘ₗ (ρ g).toLinearEquiv.toLinearMap ∘ₗ T1.symm.toLinearMap
    have hR : ∀ z, R z = T1 (ρ g (T1.symm z)) := fun z => rfl
    let f : Dual ℝ (PT4Fin.Eh 4) := (innerSL ℝ x).toLinearMap ∘ₗ T1.symm.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ)
    have hf : ∀ c z, f (c, z) = inner ℝ x (T1.symm z) := fun c z => rfl
    have hT : PT4.MirC.IsRefl R.toAffineMap f := by
      refine ⟨⟨T1 x, ?_⟩, fun z hz => ?_, fun z => ?_, T1 x, ?_⟩
      · rw [hf]; exact fun h => hx (inner_self_eq_zero.1 h)
      · show R z = z
        have : ρ g (T1.symm z) = T1.symm z := by rw [hr]; exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hz)
        rw [hR, this]; rfl
      · show R (R z) = z
        rw [hR, hR, hr, T1.symm_apply_apply, Submodule.reflection_reflection]; rfl
      · show R (T1 x) ≠ T1 x
        rw [hR, hr, T1.symm_apply_apply]
        intro h6
        have h8 : (Submodule.span ℝ {x})ᗮ.reflection x = -x := Submodule.reflection_orthogonalComplement_singleton_eq_neg x
        exact ne_neg hx ((T1.injective h6).symm.trans h8)
    have hK : CompactSpace (Cls v) := by
      have : Subsingleton (Cls v) := ⟨fun a b => Θ.injective (sS _ _)⟩
      infer_instance
    have h6 := PT4.M4.compact_four h2 (W y) hT (fun a => ⟨s g a, by
      show T1 (ρ g (T1.symm ((W y).1 a))) = _
      exact congrArg T1 ((h8 g y a).trans (by rw [sS (g • y) y]))⟩) (Or.inr hK)
    exact absurd h6.2.2.1 (by omega)

/-- the conclusion of Theorem A is false at d = 4, N = 9, without the condition on the reflections -/
theorem needed : ∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (Ed 4 ≃ₗᵢ[ℝ] Ed 4)) (S : Set (Unit → ℝ)) (_ : MulAction G S),
    Function.Injective ρ ∧ Basic S ∧ S.Nonempty ∧ (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : Unit → ℝ)) ∧ ¬ SymPoly ρ S 9 := by
  obtain ⟨G, iG, fG, ρ, S, act, a, b, c, e, n⟩ := needed_geo
  exact ⟨G, iG, fG, ρ, S, act, a, b, c, e, fun ⟨V, fV, v, s, Θ, h1, h2, _, h4⟩ => n ⟨V, fV, v, _, Θ, h1, h2, h4⟩⟩

end PT4.Syd

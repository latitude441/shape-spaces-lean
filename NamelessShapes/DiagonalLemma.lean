/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.RankBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The diagonal lemma with the homomorphism of the signs

=== HAND PROOF
`diagonal_model` gives a realization `w'` in the class of `w` and signs `χ(u) ∈ {1,-1}^d` with `w'_(φ(u) a) = χ(u) w'_a` for all names `a`. The vertices of `w'` span `ℝ^d` affinely and are not in a hyperplane `x_i = 0`, so for each `i` some vertex has its coordinate `i` different from `0`. Hence the signs are determined: if `χ, χ' ∈ {1,-1}` and `χ t = χ' t` with `t ≠ 0`, then `χ = χ'`.
Compare `w'_(φ(u u') a) = χ(u u') w'_a` with `w'_(φ(u) φ(u') a) = χ(u) χ(u') w'_a`: so `χ(u u') = χ(u) χ(u')`. If `χ(u) = 1`, then `w'_(φ(u) a) = w'_a` for all `a`. The vertices of `w'` are different points, so `φ(u) = 1`, and `u = 1` since `φ` is injective. So `χ` is injective, and `2^m ≤ 2^d`.

=== FIDELITY
`v` is a `d`-polytope, `w` a realization. The subgroup `Γ` of `Aut(P)` that is isomorphic to `(ℤ/2)^m` is given by an injective homomorphism `φ` of `{1,-1}^m` to the permutations of the names; that `Γ` fixes the class `[w]` means that each `φ(u)` is a projective map of `w` to itself, and this puts `φ(u)` in `Aut(P)`. The conclusion is the whole lemma: `w'` in the class of `w`, an injective homomorphism `χ` to `{1,-1}^d`, the group of the diagonal matrices with entries `±1`, with `w'_(φ(u) a) = χ(u) w'_a`, and `m ≤ d`. `m` and `d` are arbitrary.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `diagonal_lemma` SAME as Lemma 8.5.
-/

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **The diagonal lemma, whole statement.** -/
theorem diagonal_lemma {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Realization v) {m : ℕ} (φ : (Fin m → ℤˣ) →* Equiv.Perm V) (inj : Function.Injective φ) (hφ : ∀ u, IsProjIso w.1 w.1 (φ u)) :
    (∀ u, φ u ∈ Aut v) ∧
    (∃ (w' : Realization v) (χ : (Fin m → ℤˣ) →* (Fin d → ℤˣ)), cls w' = cls w ∧ Function.Injective χ ∧ ∀ u a i, w'.1 (φ u a) i = ((χ u i : ℤ) : ℝ) * w'.1 a i) ∧ m ≤ d := by
  have aut : ∀ u, φ u ∈ Aut v := fun u => PT4.Cor.aut_of_proj (hφ u)
  obtain ⟨w', χ, h1, h2⟩ := diagonal_model hv w φ hφ
  have h3 : ∀ u a i, w'.1 (φ u a) i = ((χ u i : ℤ) : ℝ) * w'.1 a i := fun u a i => congrFun (h2 u a) i
  -- each coordinate is not zero at some vertex
  have nz : ∀ i, ∃ a, w'.1 a i ≠ 0 := fun i => by
    by_contra q
    push Not at q
    have sp : affineSpan ℝ (Set.range w'.1) = ⊤ := w'.2.1.1
    have le : affineSpan ℝ (Set.range w'.1) ≤ (LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace := affineSpan_le.2 (by rintro _ ⟨a, rfl⟩; exact q a)
    have := le (by rw [sp]; exact AffineSubspace.mem_top ℝ _ (fun _ => (1 : ℝ)))
    have : (1 : ℝ) = 0 := this
    exact one_ne_zero this
  have det : ∀ i (e e' : ℤˣ), (∀ a, ((e : ℤ) : ℝ) * w'.1 a i = ((e' : ℤ) : ℝ) * w'.1 a i) → e = e' := fun i e e' h => by
    obtain ⟨a, ha⟩ := nz i
    have := mul_right_cancel₀ ha (h a)
    exact Units.ext (by exact_mod_cast this)
  let X : (Fin m → ℤˣ) →* (Fin d → ℤˣ) :=
    { toFun := χ
      map_one' := funext fun i => det i _ _ fun a => by rw [← h3, map_one]; simp
      map_mul' := fun u u' => funext fun i => det i _ _ fun a => by
        rw [← h3, map_mul, Equiv.Perm.mul_apply, h3, h3, Pi.mul_apply, Units.val_mul]; push_cast; ring }
  have Xi : Function.Injective X := (injective_iff_map_eq_one X).2 fun u hu => by
    have hu : χ u = 1 := hu
    refine inj ((Equiv.ext fun a => ?_).trans (map_one φ).symm)
    refine w'.2.1.2.injective (funext fun i => ?_)
    rw [h3, hu]; simp
  refine ⟨aut, ⟨w', X, h1, Xi, h3⟩, ?_⟩
  have c := Fintype.card_le_of_injective X Xi
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_units_int] at c
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 c

end NamelessShapes.Reflections

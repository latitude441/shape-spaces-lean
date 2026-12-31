/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.AffineClasses

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Realizations modulo all affine maps

=== HAND PROOF
Let `Ψ` be the homeomorphism of `affine_classes` from the affine classes with names to `S × ℝ^d`; a renaming by `s(h)` becomes `(y, u) ↦ (h y, ρ(h) u)`.
Let an affine bijection take the vertices of `w` to those of `w'`, the vertex `a` to the vertex `σ a`. It is a projective map, so `σ` is an automorphism, `σ = s(h)`. Let `u` be `w` with the names changed by `s(h)`. Then `u` and `w'` are affinely equivalent with names, so `Ψ[w'] = Ψ[u] = h Ψ[w]`. Conversely if `Ψ[w'] = h Ψ[w]`, then `Ψ[w'] = Ψ[u]` for this `u`, so `u` and `w'` are affinely equivalent with names, and `w`, `w'` without names. So `Ψ` induces a bijection `Ψ₀` of the quotients, and it is a homeomorphism, since both have the quotient topology.
Deformation. The maps `[y] ↦ [(y, 0)]` and `[(y, u)] ↦ [y]` are well defined and continuous, and the second is a left inverse of the first. The homotopy `[(y, u)] ↦ [(y, (1-λ) u)]`, `0 ≤ λ ≤ 1`, is well defined, since `ρ(h)` is linear. It is continuous, since `[0,1]` is locally compact and so the product of the quotient map with `[0,1]` is a quotient map. It begins with the identity, ends with `[(y, u)] ↦ [(y, 0)]`, and fixes all points `[(y, 0)]` at all times.

=== FIDELITY
`AffineSpace v` is the space of the realizations modulo the affine maps that respect the names, and `AffineSpace₀ v` is that modulo all affine maps: `w ∼ w'` if an affine bijection takes the vertices of `w` to the vertices of `w'` after some bijection of the names; both have the quotient topology. `PairOrbits ρ S` is `(S × ℝ^d)/G` for `h (y, u) = (h y, ρ(h) u)`.
The hypotheses are the clauses (i), (ii) of Theorem D and the clause (iv) on the named vertices. The conclusion is the whole printed corollary: `Ψ`, its first component `Θ`, the action of a renaming; the homeomorphism `Ψ₀` onto `(S × ℝ^d)/G` that `Ψ` induces; and `S/G` as a strong deformation retract: an injection `i` of `S/G` with a continuous left inverse `r` (so `i` is a homeomorphism onto its image) and a homotopy from the identity to `i ∘ r` that fixes each point of the image of `i` at all times. The retraction `r` takes the class of `w` to the orbit of `Θ [w]`, the class without names in `M_0(P) = S/G`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `affine_classes_printed` SAME as Corollary 4.2, with the last sentence. `pairOrbits_retract` SAME as the end of the last sentence, on the strong deformation retract.
-/

open Set Topology

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- the space of the realizations modulo all affine maps, without names -/
abbrev AffineSpace₀ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type :=
  Quot fun w w' : Realization v => ∃ (σ : Equiv.Perm V) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (t : Fin d → ℝ), Function.Bijective L ∧ ∀ a, w'.1 (σ a) = L (w.1 a) + t

/-- `(S × ℝ^d)/G` with the action `h (y, u) = (h y, ρ(h) u)` and the quotient topology -/
abbrev PairOrbits {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) (S : Type) [MulAction G S] : Type :=
  Quot fun p q : S × EuclideanSpace ℝ (Fin d) => ∃ h : G, q = (h • p.1, ρ h p.2)

/-- `S/G` is a strong deformation retract of `(S × ℝ^d)/G` -/
theorem pairOrbits_retract {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] :
    ∃ (i : C(OrbitSpace G S, PairOrbits ρ S)) (r : C(PairOrbits ρ S, OrbitSpace G S)), (∀ y, i (Quot.mk _ y) = Quot.mk _ (y, 0)) ∧ (∀ p, r (Quot.mk _ p) = Quot.mk _ p.1) ∧
      (∀ o, r (i o) = o) ∧ Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id _) (i.comp r) (Set.range i)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let i : C(OrbitSpace G S, PairOrbits ρ S) := ⟨Quot.lift (fun y => Quot.mk _ (y, (0 : E))) fun y y' ⟨h, e⟩ => Quot.sound ⟨h, by rw [map_zero, e]⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))⟩
  let r : C(PairOrbits ρ S, OrbitSpace G S) := ⟨Quot.lift (fun p => Quot.mk _ p.1) fun p q ⟨h, e⟩ => Quot.sound ⟨h, by rw [e]⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_fst)⟩
  let K : unitInterval × PairOrbits ρ S → PairOrbits ρ S := fun q => Quot.lift (fun p : S × E => (Quot.mk _ (p.1, (1 - (q.1 : ℝ)) • p.2) : PairOrbits ρ S))
    (fun p p' ⟨h, e⟩ => Quot.sound ⟨h, by rw [e, map_smul]⟩) q.2
  have Kc : Continuous K := by
    refine Topology.IsQuotientMap.continuous_lift_prod_right (f := (Quot.mk _ : S × E → PairOrbits ρ S)) isQuotientMap_quot_mk ?_
    show Continuous fun p : unitInterval × (S × E) => (Quot.mk _ (p.2.1, (1 - (p.1 : ℝ)) • p.2.2) : PairOrbits ρ S)
    exact continuous_quot_mk.comp (by fun_prop)
  refine ⟨i, r, fun y => rfl, fun p => rfl, by rintro ⟨y⟩; rfl, ⟨{ toFun := K, continuous_toFun := Kc, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩⟩
  · rintro ⟨p⟩
    show (Quot.mk _ (p.1, (1 - (0 : ℝ)) • p.2) : PairOrbits ρ S) = Quot.mk _ p
    rw [sub_zero, one_smul]
  · rintro ⟨p⟩
    show (Quot.mk _ (p.1, (1 - (1 : ℝ)) • p.2) : PairOrbits ρ S) = Quot.mk _ (p.1, 0)
    rw [sub_self, zero_smul]
  · rintro t _ ⟨⟨y⟩, rfl⟩
    show (Quot.mk _ (y, (1 - (t : ℝ)) • (0 : E)) : PairOrbits ρ S) = Quot.mk _ (y, 0)
    rw [smul_zero]

/-- **Affine realizations, whole statement.** Let `Θ` and `W` be as in Theorem D, and let the named vertices of each realization determine projective maps. The space of the realizations modulo the affine maps that respect the names is homeomorphic to `S × ℝ^d`
over `S`, and a renaming by `s(h)` becomes `(y, u) ↦ (h y, ρ(h) u)`. The space of the realizations modulo all affine maps is `(S × ℝ^d)/G`, and it has `S/G` as a strong deformation retract. -/
theorem affine_classes_printed {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) :
    ∃ (Ψ : AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d)) (Ψ₀ : AffineSpace₀ v ≃ₜ PairOrbits ρ S),
      (∀ w, (Ψ (Quot.mk _ w)).1 = Θ (cls w)) ∧
      (∀ (h : G) (w w' : Realization v), IsRenamed (s h : Equiv.Perm V) w w' → Ψ (Quot.mk _ w') = (h • (Ψ (Quot.mk _ w)).1, ρ h (Ψ (Quot.mk _ w)).2)) ∧
      (∀ w, Ψ₀ (Quot.mk _ w) = Quot.mk _ (Ψ (Quot.mk _ w))) ∧
      ∃ (i : C(OrbitSpace G S, AffineSpace₀ v)) (r : C(AffineSpace₀ v, OrbitSpace G S)), (∀ w, r (Quot.mk _ w) = Quot.mk _ (Θ (cls w))) ∧ (∀ o, r (i o) = o) ∧
        Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id _) (i.comp r) (Set.range i)) := by
  obtain ⟨Ψ, h1, h2⟩ := affine_classes ρ v hv s Θ W H D
  -- the two relations
  have fwd : ∀ w w' : Realization v, (∃ (σ : Equiv.Perm V) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (t : Fin d → ℝ), Function.Bijective L ∧ ∀ a, w'.1 (σ a) = L (w.1 a) + t) →
      ∃ h : G, Ψ (Quot.mk _ w') = (h • (Ψ (Quot.mk _ w)).1, ρ h (Ψ (Quot.mk _ w)).2) := by
    rintro w w' ⟨σ, L, t, hL, e⟩
    let l := LinearEquiv.ofBijective L hL
    have pr : PU6.IsProjIso w.1 w'.1 σ := ⟨(shear (d := d) 0 (-l.symm t)).trans (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) l), fun _ => 1, fun a => ⟨one_pos, by
      refine Prod.ext (by simp [shear]) ?_
      show l (w.1 a - (1 : ℝ) • -l.symm t) = (1 : ℝ) • w'.1 (σ a)
      rw [one_smul, one_smul, e a, sub_neg_eq_add, map_add, l.apply_symm_apply]; rfl⟩⟩
    have hσ : σ ∈ Aut v := PT4.Cor.aut_of_proj pr
    obtain ⟨h, hh⟩ := s.surjective ⟨σ, hσ⟩
    have hh' : (s h : Equiv.Perm V) = σ := by rw [hh]
    obtain ⟨u, hu, -⟩ := exists_renamed (s h) w
    refine ⟨h, ?_⟩
    rw [← h2 h w u hu]
    refine (congrArg Ψ (Quot.sound ⟨L, t, hL, fun b => ?_⟩)).symm
    obtain ⟨a, rfl⟩ := σ.surjective b
    have := hu a
    rw [hh'] at this
    rw [e, this]
  have bwd : ∀ (w w' : Realization v) (h : G), Ψ (Quot.mk _ w') = (h • (Ψ (Quot.mk _ w)).1, ρ h (Ψ (Quot.mk _ w)).2) →
      (Quot.mk _ w : AffineSpace₀ v) = Quot.mk _ w' := fun w w' h e => by
    obtain ⟨u, hu, -⟩ := exists_renamed (s h) w
    rw [← h2 h w u hu] at e
    have q : AffEq u w' := (affEq_equiv.quot_mk_eq_iff _ _).1 (Ψ.injective e).symm
    obtain ⟨L, t, hL, k⟩ := q
    exact Quot.sound ⟨(s h : Equiv.Perm V), L, t, hL, fun a => by rw [k, hu a]⟩
  let f : AffineSpace₀ v → PairOrbits ρ S := Quot.lift (fun w => Quot.mk _ (Ψ (Quot.mk _ w))) fun w w' h => Quot.sound (fwd w w' h)
  let q : AffineSpace v → AffineSpace₀ v := Quot.lift (fun w => Quot.mk _ w) fun w w' ⟨L, t, hL, k⟩ => Quot.sound ⟨1, L, t, hL, k⟩
  have qc : Continuous q := continuous_quot_lift _ continuous_quot_mk
  let g : PairOrbits ρ S → AffineSpace₀ v := Quot.lift (fun p => q (Ψ.symm p)) fun p p' ⟨h, e⟩ => by
    obtain ⟨w, hw⟩ := Quot.exists_rep (Ψ.symm p)
    obtain ⟨w', hw'⟩ := Quot.exists_rep (Ψ.symm p')
    rw [← hw, ← hw']
    refine bwd w w' h ?_
    rw [hw, hw', Ψ.apply_symm_apply, Ψ.apply_symm_apply, e]
  let Ψ₀ : AffineSpace₀ v ≃ₜ PairOrbits ρ S :=
    { toFun := f
      invFun := g
      left_inv := by rintro ⟨w⟩; exact congrArg q (Ψ.symm_apply_apply (Quot.mk _ w))
      right_inv := by
        rintro ⟨p⟩
        obtain ⟨w, hw⟩ := Quot.exists_rep (Ψ.symm p)
        show f (q (Ψ.symm p)) = _
        rw [← hw]
        show Quot.mk _ (Ψ (Quot.mk _ w)) = _
        rw [hw, Ψ.apply_symm_apply]
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (Ψ.continuous.comp continuous_quot_mk))
      continuous_invFun := continuous_quot_lift _ (qc.comp Ψ.symm.continuous) }
  obtain ⟨i, r, -, r1, ri, ⟨K⟩⟩ := pairOrbits_retract ρ S
  let A : C(AffineSpace₀ v, PairOrbits ρ S) := ⟨Ψ₀, Ψ₀.continuous⟩
  let B : C(PairOrbits ρ S, AffineSpace₀ v) := ⟨Ψ₀.symm, Ψ₀.symm.continuous⟩
  refine ⟨Ψ, Ψ₀, h1, h2, fun w => rfl, B.comp i, r.comp A, fun w => ?_, fun o => ?_, ⟨{ toFun := fun p => Ψ₀.symm (K (p.1, Ψ₀ p.2)), continuous_toFun := ?_, map_zero_left := fun x => ?_, map_one_left := fun x => ?_, prop' := ?_ }⟩⟩
  · show r (Quot.mk _ (Ψ (Quot.mk _ w))) = _
    rw [r1, h1]
  · show r (Ψ₀ (Ψ₀.symm (i o))) = o
    rw [Ψ₀.apply_symm_apply, ri]
  · exact Ψ₀.symm.continuous.comp (K.continuous.comp (continuous_fst.prodMk (Ψ₀.continuous.comp continuous_snd)))
  · show Ψ₀.symm (K (0, Ψ₀ x)) = x
    rw [K.apply_zero]; exact Ψ₀.symm_apply_apply x
  · show Ψ₀.symm (K (1, Ψ₀ x)) = Ψ₀.symm (i (r (Ψ₀ x)))
    rw [K.apply_one]; rfl
  · rintro t _ ⟨o, rfl⟩
    show Ψ₀.symm (K (t, Ψ₀ (Ψ₀.symm (i o)))) = Ψ₀.symm (i o)
    rw [Ψ₀.apply_symm_apply]
    exact congrArg Ψ₀.symm (K.prop' t (i o) ⟨o, rfl⟩)

end NamelessShapes.Reflections

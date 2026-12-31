/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.OddInvariants
public import NamelessShapes.ReflectionFreeGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Orbits with stabilizers of odd order

=== HAND PROOF
`odd_part_basic`. A finite group has even order if and only if it has an element of order two; so the stabilizer of `y` has odd order if and only if no element of even order fixes `y`. By Lemma 2.2 `S` can be replaced by a closed basic set on which `A` permutes the coordinates. By `OddInvariants` the invariants give a proper map whose fibres on `S` are the orbits, so they give a homeomorphism of `S/A` to the image. The orbits with odd stabilizer go to the part of the image
that is given by finitely many strict inequalities, and this part is a basic set.
`odd_part_shape`. The shape space with names of `P` is homeomorphic to a basic set on which `Aut(P)` acts by regular maps, and `M_0(P)` is its quotient; apply the first statement. The stabilizer of a class with names is its group of projective symmetries.
`odd_group`. If `|Aut(P)|` is odd, all stabilizers have odd order, so `M_0(P)` is homeomorphic to a basic set `R`. Theorem C with the trivial group gives `P'` with `M(P') ≅ M_0(P') ≅ R`.

=== FIDELITY
`odd_part_basic`: `A` finite, `S` a basic set (may be empty), `A` acts by basic maps. The set of the orbits all of whose points have a stabilizer of odd order is open in `S/A` (quotient topology), and with the subspace topology it is homeomorphic to a basic set. `odd_part_shape`: the same for `M_0(P)`, for each polytope of each dimension; the condition is on the group of the automorphisms that fix the class with names of `w`. If the action is free, or `|Aut(P)|` is odd, the subset is the whole space.
`odd_group`: `|Aut(P)|` odd, `P` of any dimension, `e ≥ 4`: there is an `e`-polytope `P'` with `M(P') ≅ M_0(P)` and `M_0(P') ≅ M_0(P)`. No converse is claimed.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `odd_part_basic` STRONGER. `odd_part_shape` SAME. `odd_group` SAME.
-/


open Set Topology MvPolynomial

namespace NamelessShapes.Reflections

section general

variable {A ν : Type} [Group A] [Finite A] [Finite ν] {S : Set (ν → ℝ)} [MulAction A S]

omit [Finite ν] in
/-- the stabilizer is odd when no element of even order fixes the point -/
theorem odd_iff (y : S) : Odd (Nat.card (MulAction.stabilizer A y)) ↔ ∀ g : A, Even (orderOf g) → g • y ≠ y := by
  constructor
  · intro h g hg e
    have h1 : orderOf (⟨g, e⟩ : MulAction.stabilizer A y) = orderOf g := Subgroup.orderOf_mk g e
    have h2 := orderOf_dvd_natCard (⟨g, e⟩ : MulAction.stabilizer A y)
    rw [h1] at h2
    exact Nat.not_even_iff_odd.2 h (hg.trans_dvd h2)
  · intro h
    by_contra q
    rw [Nat.not_odd_iff_even] at q
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := MulAction.stabilizer A y) 2 q.two_dvd
    refine h g.1 ?_ g.2
    rw [Subgroup.orderOf_coe, hg]; exact even_two

/-- **Orbits with odd stabilizers.** A finite group `A` acts on a basic set `S` by basic maps. The orbits of the points whose stabilizer has odd order form an open subset of `S/A`, and this subset is homeomorphic to a basic set. -/
theorem odd_part_basic (hA : ∀ g : A, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) :
    IsOpen {c : MulAction.orbitRel.Quotient A S | ∀ y : S, Quotient.mk _ y = c → Odd (Nat.card (MulAction.stabilizer A y))} ∧
    ∃ (κ : Type) (_ : Fintype κ) (R : Set (κ → ℝ)), PT4.G.Basic R ∧ Nonempty ({c : MulAction.orbitRel.Quotient A S | ∀ y : S, Quotient.mk _ y = c → Odd (Nat.card (MulAction.stabilizer A y))} ≃ₜ R) := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨st, fst, T, π, ι, ⟨E, P, t1⟩, t2, t3, t4, -, -⟩ := PL.N1.lem_model_types (S := S) hA 0 isAlgebraic_zero
  have := Fintype.ofFinite st
  let O : Set (MulAction.orbitRel.Quotient A S) := {c | ∀ y : S, Quotient.mk _ y = c → Odd (Nat.card (MulAction.stabilizer A y))}
  let f : S → Inv π P → ℝ := fun y => val π P (ι y).1
  have fc : Continuous f := (val_cont π P).comp (continuous_subtype_val.comp ι.continuous)
  have fcl : IsClosedMap f := (val_proper π P).isClosedMap.comp (t2.isClosedMap_subtype_val.comp ι.isClosedMap)
  have ker : ∀ y y', f y = f y' ↔ ∃ g : A, g • y = y' := fun y y' => by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := val_sep π P h
      exact ⟨g, ι.injective (Subtype.ext (funext fun i => by rw [t4]; exact (hg i).symm))⟩
    · rintro ⟨g, rfl⟩
      have : (ι (g • y)).1 = fun i => (ι y).1 ((π g).symm i) := funext fun i => t4 g y i
      show _ = val π P (ι (g • y)).1
      rw [this, val_inv]
  have odd : ∀ y, f y ∈ Pos π P ↔ Odd (Nat.card (MulAction.stabilizer A y)) := fun y => by
    rw [odd_iff, pos_iff]
    have fx : ∀ g : A, (∀ i, (ι y).1 (π g i) = (ι y).1 i) ↔ g • y = y := fun g => by
      constructor
      · intro h
        refine ι.injective (Subtype.ext (funext fun i => ?_))
        rw [t4]
        have := h ((π g).symm i)
        rw [Equiv.apply_symm_apply] at this; exact this.symm
      · intro h i
        have := t4 g y (π g i)
        rw [h, Equiv.symm_apply_apply] at this; exact this
    refine forall₂_congr fun g _ => ?_
    rw [Ne, ← fx g]; push Not; rfl
  have memO : ∀ y : S, (Quotient.mk _ y : MulAction.orbitRel.Quotient A S) ∈ O ↔ Odd (Nat.card (MulAction.stabilizer A y)) := fun y => by
    constructor
    · intro h; exact h y rfl
    · intro h y' e
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact e)
      rw [← odd, show f y' = f y from ((ker _ _).2 ⟨g, hg⟩).symm, odd]; exact h
  have posO : IsOpen (Pos π P) := by
    have : Pos π P = ⋂ k : Fin ((Ev A).card + 1), {c | 0 < c ⟨_, inv2 π P (Nat.lt_succ_iff.1 k.2)⟩} := by
      ext c; rw [Set.mem_iInter]
      exact ⟨fun h k => h k.1 (Nat.lt_succ_iff.1 k.2), fun h k hk => h ⟨k, Nat.lt_succ_iff.2 hk⟩⟩
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply _)
  have oO : IsOpen O := by
    refine (isQuotientMap_quotient_mk' (s := MulAction.orbitRel A S)).isOpen_preimage.1 ?_
    have : (fun y => (Quotient.mk _ y : MulAction.orbitRel.Quotient A S)) ⁻¹' O = f ⁻¹' Pos π P := Set.ext fun y => (memO y).trans (odd y).symm
    exact this ▸ posO.preimage fc
  refine ⟨oO, Inv π P, inferInstance, val π P '' T ∩ Pos π P, image_basic π P E T t1 t3, ?_⟩
  let fb : MulAction.orbitRel.Quotient A S → Inv π P → ℝ := Quotient.lift (s := MulAction.orbitRel _ _) f fun a b hab => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
    exact ((ker _ _).2 ⟨g, hg⟩).symm
  have fbc : Continuous fb := Continuous.quotient_lift fc _
  have fbm : ∀ c, fb c ∈ val π P '' T ∩ Pos π P ↔ c ∈ O := fun c => by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    exact ⟨fun h => (memO y).2 ((odd y).1 h.2), fun h => ⟨⟨_, (ι y).2, rfl⟩, (odd y).2 ((memO y).1 h)⟩⟩
  let F : O → (val π P '' T ∩ Pos π P : Set (Inv π P → ℝ)) := fun c => ⟨fb c.1, (fbm _).2 c.2⟩
  have Fc : Continuous F := (fbc.comp continuous_subtype_val).subtype_mk _
  have Fb : Function.Bijective F := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      obtain ⟨g, hg⟩ := (ker _ _).1 (congrArg Subtype.val h)
      exact Subtype.ext (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
      obtain ⟨y, hy⟩ := ι.surjective ⟨x, hx⟩
      have e : f y = val π P x := by show val π P (ι y).1 = _; rw [hy]
      exact ⟨⟨Quotient.mk _ y, (memO y).2 ((odd y).1 (by rw [e]; exact hp))⟩, Subtype.ext e⟩
  have Fcl : IsClosedMap F := fun Z hZ => by
    obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hZ
    have e : F '' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' (f '' ((fun c => Quotient.mk (MulAction.orbitRel A S) c) ⁻¹' C)) := by
      ext t; constructor
      · rintro ⟨⟨x, hx⟩, hx2, rfl⟩
        obtain ⟨c, rfl⟩ := Quotient.exists_rep x
        exact ⟨c, hx2, rfl⟩
      · rintro ⟨c, hc, h⟩
        have h : f c = t.1 := h
        exact ⟨⟨Quotient.mk _ c, (memO c).2 ((odd c).1 (by rw [h]; exact t.2.2))⟩, hc, Subtype.ext h⟩
    rw [e]
    exact (fcl _ (hC.preimage continuous_quotient_mk')).preimage continuous_subtype_val
  exact ⟨(Equiv.ofBijective F Fb).toHomeomorphOfContinuousClosed Fc Fcl⟩

end general

open PT4.G (Cls cl Cls0 cl0 G2_all Reg)
open PT4.Grp (combAut)

/-- **Shape spaces without names at odd stabilizers.** For each polytope `P` the classes without names whose group of projective symmetries has odd order form an open subset of `M_0(P)` that is homeomorphic to a basic set. -/
theorem odd_part_shape {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) :
    IsOpen {c : Cls0 v | ∀ w, cl0 w = c → Odd (Nat.card (MulAction.stabilizer (combAut v) (cl w)))} ∧
    ∃ (κ : Type) (_ : Fintype κ) (R : Set (κ → ℝ)), PT4.G.Basic R ∧ Nonempty ({c : Cls0 v | ∀ w, cl0 w = c → Odd (Nat.card (MulAction.stabilizer (combAut v) (cl w)))} ≃ₜ R) := by
  classical
  obtain ⟨ν, S, G, Θ, hI, -, ⟨c1, c2⟩, b1, W, b2, b3⟩ := G2_all d V v hv Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  have := hI.finν
  have : Finite (combAut v) := inferInstance
  let Θh : Cls v ≃ₜ S := ⟨Θ, c1, c2⟩
  let _ : MulAction (combAut v) S :=
    { smul := fun α y => Θ (α • Θ.symm y)
      one_smul := fun y => by show Θ ((1 : combAut v) • Θ.symm y) = y; rw [one_smul, Θ.apply_symm_apply]
      mul_smul := fun α β y => by show Θ ((α * β) • Θ.symm y) = Θ (α • Θ.symm (Θ (β • Θ.symm y))); rw [Θ.symm_apply_apply, mul_smul] }
  have sm : ∀ (α : combAut v) (c : Cls v), Θ (α • c) = α • Θ c := fun α c => by show _ = Θ (α • Θ.symm (Θ c)); rw [Θ.symm_apply_apply]
  have rg : ∀ (α : combAut v) n, Reg (Subtype.val : S → ν → ℝ) fun y => ((α • y : S) : ν → ℝ) n := fun α n => by
    have e : (fun y : S => ((α • y : S) : ν → ℝ) n) = fun y => (Θ (cl (PT4.Cor.rn α (W y)))).1 n := funext fun y => by
      show (Θ (α • Θ.symm y)).1 n = _; rw [← b2]; rfl
    rw [e]
    exact PT4.G.Reg.comp' (co' := PT4.G.coord (v := v)) (m := fun y => PT4.Cor.rn α (W y)) (fun p => by
      have : (fun y => PT4.G.coord (PT4.Cor.rn α (W y)) p) = fun y => (W y).1 (α.1.symm p.1) p.2 := funext fun y => by show (PT4.Cor.rn α (W y)).1 p.1 p.2 = _; rw [PT4.Cor.rn_apply']
      rw [this]; exact b3 _ _) (f := fun w => (Θ (cl w)).1 n) (b1 n)
  obtain ⟨o1, κ, fκ, R, hR, ⟨h⟩⟩ := odd_part_basic (A := combAut v) (S := S) fun α => Short4.A.reg_basic hI.basic (rg α)
  obtain ⟨H, hH⟩ := PL.N1.lem_forget (v := v)
  -- the orbit spaces
  let K : MulAction.orbitRel.Quotient (combAut v) (Cls v) ≃ₜ MulAction.orbitRel.Quotient (combAut v) S :=
    { toFun := Quotient.lift (s := MulAction.orbitRel _ _) (fun c => Quotient.mk (MulAction.orbitRel _ _) (Θ c)) fun a b hab => by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, by show g • Θ b = Θ a; rw [← sm]; exact congrArg Θ hg⟩)
      invFun := Quotient.lift (s := MulAction.orbitRel _ _) (fun y => Quotient.mk (MulAction.orbitRel _ _) (Θ.symm y)) fun a b hab => by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, by show g • Θ.symm b = Θ.symm a; rw [← hg]; show _ = Θ.symm (g • b); rw [Equiv.eq_symm_apply, sm, Θ.apply_symm_apply]⟩)
      left_inv := fun c => by obtain ⟨c, rfl⟩ := Quotient.exists_rep c; exact congrArg (Quotient.mk _) (Θ.symm_apply_apply c)
      right_inv := fun c => by obtain ⟨c, rfl⟩ := Quotient.exists_rep c; exact congrArg (Quotient.mk _) (Θ.apply_symm_apply c)
      continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp c1) _
      continuous_invFun := Continuous.quotient_lift (continuous_quotient_mk'.comp c2) _ }
  have stb : ∀ c : Cls v, Nat.card (MulAction.stabilizer (combAut v) (Θ c)) = Nat.card (MulAction.stabilizer (combAut v) c) := fun c => by
    have : MulAction.stabilizer (combAut v) (Θ c) = MulAction.stabilizer (combAut v) c := by
      ext α; rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← sm]; exact Θ.injective.eq_iff
    rw [this]
  let J : Cls0 v ≃ₜ MulAction.orbitRel.Quotient (combAut v) S := H.symm.trans K
  have hJ : ∀ w, J (cl0 w) = Quotient.mk _ (Θ (cl w)) := fun w => by
    show K (H.symm (cl0 w)) = _
    rw [← hH, H.symm_apply_apply]; rfl
  have mem : ∀ c : Cls0 v, (∀ w, cl0 w = c → Odd (Nat.card (MulAction.stabilizer (combAut v) (cl w)))) ↔ ∀ y : S, Quotient.mk _ y = J c → Odd (Nat.card (MulAction.stabilizer (combAut v) y)) := fun c => by
    constructor
    · intro q y hy
      obtain ⟨c', rfl⟩ := Θ.surjective y
      obtain ⟨w, rfl⟩ := PT4.G.cl_surj c'
      rw [stb]; exact q w (J.injective ((hJ w).trans hy))
    · intro q w hw
      rw [← stb]; exact q _ (by rw [← hw, hJ])
  refine ⟨?_, κ, fκ, R, hR, ⟨(J.subtype mem).trans h⟩⟩
  have := o1.preimage J.continuous
  convert this using 1
  exact Set.ext fun c => mem c

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **A 4-polytope for the odd part.** Let `P` be a polytope with an automorphism group of odd order. Then for each `e ≥ 4` there is an `e`-polytope `P'` with `M(P') ≅ M_0(P') ≅ M_0(P)`. -/
theorem odd_group {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) (ho : Odd (Nat.card (Aut v))) (e : ℕ) (he : 4 ≤ e) :
    ∃ (V' : Type) (_ : Fintype V') (v' : V' → Fin e → ℝ), Challenge.IsPolytope v' ∧ Nonempty (ShapeSpace v' ≃ₜ ShapeSpace₀ v) ∧ Nonempty (ShapeSpace₀ v' ≃ₜ ShapeSpace₀ v) := by
  obtain ⟨-, κ, fκ, R, hR, ⟨h⟩⟩ := odd_part_shape (v := v) hv
  have all : ∀ c : Cls0 v, ∀ w, cl0 w = c → Odd (Nat.card (MulAction.stabilizer (combAut v) (cl w))) := fun c w _ => ho.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)
  let h' : Cls0 v ≃ₜ R := ((Homeomorph.Set.univ (Cls0 v)).symm.trans (Homeomorph.setCongr (Set.eq_univ_of_forall all).symm)).trans h
  have ne : R.Nonempty := ⟨_, (h' (cl0 ⟨v, hv, fun Z => by simp⟩)).2⟩
  let _ : MulAction Unit R := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hb : ActsByBasicMaps Unit R := Remarks.ActsByPolynomials.basic hR fun _ => ⟨fun i => X i, fun y i => (aeval_X _ i).symm⟩
  obtain ⟨V', fV', v', -, Θ, Θ₀, -, h2, -, -⟩ := theorem_C.1 e he Unit (theorem_C.2 e Unit (by rw [Nat.card_unique]; omega)) κ R hR ne hb 0
  have tr : ∀ x y : R, (∃ g : Unit, g • x = y) → x = y := fun x y ⟨_, h⟩ => h
  let q : OrbitSpace Unit R ≃ₜ R :=
    { toFun := Quot.lift id tr
      invFun := Quot.mk _
      left_inv := by rintro ⟨x⟩; rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift _ continuous_id
      continuous_invFun := continuous_quot_mk }
  exact ⟨V', fV', v', h2, ⟨Θ.trans h'.symm⟩, ⟨(Θ₀.trans q).trans h'.symm⟩⟩

end NamelessShapes.Reflections

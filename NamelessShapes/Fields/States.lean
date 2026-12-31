/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.States
public import Library.GroupWithMarkedFaces.AssemblyEveryClass

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
state_exR. The action is already by regular maps, so no new coordinates are needed. S is the set of the solutions of finitely many equations and strict inequalities, and this is the form that the assembly theorem asks for. Take the identity for Psi. The coordinates of Psi(y) and of its inverse are the coordinates of y. The constants of Q(kappa) are regular, because the regular functions are closed under +, * and 1/f and contain the constant kappa (`alg_adjoin`).
regular_back. A function that is regular on the new set is a quotient of two polynomials in the coordinates of Psi(y), and these are regular in y (`alg_comp`).
times_point. Let kappa be algebraic. The set S x {kappa} is basic: use the equations and inequalities of S, and the equation and the two inequalities that isolate kappa. Let g act on the first coordinates. The new coordinate is constant, so the action is by regular maps, and the constant kappa is a coordinate. The projection to S is a homeomorphism. Its coordinates are coordinates.

=== STATEMENTS
* state_exR : Let a group G act by regular maps on a basic set S in finitely many real coordinates, and let the constant function kappa be regular on S. There are a basic set in the form of the assembly theorem with an action of G by regular maps and an equivariant homeomorphism Psi from S to it, such that each constant of Q(kappa) is regular on the new set, each old coordinate is one of the new coordinates, and the new coordinates are regular functions of the old ones.
* regular_back : A regular function on the new set, put after Psi, is regular on S.
* times_point : Let G act by regular maps on a basic set S and let kappa be a real algebraic number. Then S x {kappa} is a basic set with an action of G by regular maps on which the constant function kappa is regular, and the projection to S is an equivariant homeomorphism that forgets the last coordinate.
-/

/-! # Fields of realization with a group: the states -/

open MvPolynomial

namespace NamelessShapes.Fields

open PT4.Fp PT4.Gf

variable {G ν : Type} [Group G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G S]

/-- THE STATES FOR A REGULAR ACTION. Let G act by regular maps on a basic set S, and let the constant κ be a regular function on S. Then S is equivariantly homeomorphic by Ψ to a set `Basic E0 H0` (the form that the assembly theorem uses) on which G acts by regular maps and on which each constant of Q(κ) is regular. Ψ⁻¹ forgets coordinates and the coordinates of Ψ are regular, so Ψ is regular in both directions. Hand proof: S itself has this form and Ψ is the identity; the constants of Q(κ) are regular because the regular functions are closed under +, * and 1/f. -/
theorem state_exR (hS : PT4.G.Basic S) (hG : ∀ (g : G) k, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (g • y : S).1 k) {κ : ℝ} (hκ : PT4.G.Reg (Subtype.val : S → ν → ℝ) fun _ => κ) :
    ∃ (st : Type) (_ : Fintype st) (E0 H0 : Finset (MvPolynomial st ℚ)) (_ : MulAction G (PT4.Ari.Basic E0 H0)) (Ψ : S ≃ₜ PT4.Ari.Basic E0 H0),
      (∀ (g : G) y, Ψ (g • y) = g • Ψ y) ∧ (∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) ∧ (∀ c ∈ IntermediateField.adjoin ℚ {κ}, Reg E0 H0 fun _ => c) ∧
      (∃ ι : ν → st, ∀ x n, (Ψ.symm x).1 n = x.1 (ι n)) ∧ ∀ i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (Ψ y).1 i := by
  classical
  obtain ⟨E0, H0, e⟩ := hS
  have e' : S = PT4.Ari.Basic E0 H0 := e
  subst e'
  refine ⟨ν, Fintype.ofFinite ν, E0, H0, inferInstance, Homeomorph.refl _, fun g y => rfl, hG, fun c hc => ?_, ⟨id, fun x n => rfl⟩, fun i => ⟨X i, 1, fun y => ⟨by simp, by rw [aeval_X, map_one, div_one]; rfl⟩⟩⟩
  exact alg_adjoin (PT4.Topo.alg_reg (Subtype.val : PT4.Ari.Basic E0 H0 → ν → ℝ)) hκ hc

omit [Finite ν] in
/-- A regular function on the new set gives a regular function on S. Hand proof: a polynomial in regular functions is regular, and so is the quotient of two such functions if the denominator has no zero. -/
theorem regular_back {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)} {Ψ : S → PT4.Ari.Basic E0 H0} (hΨ : ∀ i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (Ψ y).1 i) {h : PT4.Ari.Basic E0 H0 → ℝ} (hr : Reg E0 H0 h) :
    PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => h (Ψ y) :=
  alg_comp (PT4.Topo.alg_reg (Subtype.val : S → ν → ℝ)) hr hΨ

omit [Finite ν] in
/-- THE REDUCTION TO S × {κ}. Let G act by regular maps on a basic set S, and let κ be a real algebraic number. The set S' of the points (y, κ) is basic, G acts on it by regular maps, the constant κ is regular on S', and the projection S' → S is an equivariant homeomorphism that forgets the coordinate κ. Hand proof: κ is the only solution of one polynomial equation and two strict inequalities over Q; G acts on the first coordinates only; κ is a coordinate. -/
theorem times_point (hS : PT4.G.Basic S) (hG : ∀ (g : G) k, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (g • y : S).1 k) {κ : ℝ} (hκ : IsAlgebraic ℚ κ) :
    ∃ (S' : Set (ν ⊕ Unit → ℝ)) (_ : MulAction G S') (π : S' ≃ₜ S), PT4.G.Basic S' ∧ (∀ (g : G) k, PT4.G.Reg (Subtype.val : S' → ν ⊕ Unit → ℝ) fun y => (g • y : S').1 k) ∧
      PT4.G.Reg (Subtype.val : S' → ν ⊕ Unit → ℝ) (fun _ => κ) ∧ (∀ (g : G) (y : S'), π (g • y) = g • π y) ∧ (∀ (y : S') k, (π y).1 k = y.1 (.inl k)) ∧ ∀ y : S', y.1 (.inr ()) = κ := by
  classical
  let S' : Set (ν ⊕ Unit → ℝ) := {x | (fun k => x (.inl k)) ∈ S} ∩ {x | (fun u : Unit => x (.inr u)) ∈ {z : Unit → ℝ | z () = κ}}
  have b : PT4.G.Basic S' := by
    obtain ⟨E0, H0, h⟩ := PT4.Equi.Basic.inter (PT4.Equi.Basic.pull hS (Sum.inl : ν → ν ⊕ Unit)) (PT4.Equi.Basic.pull (PT4.Syd.pt_basic hκ) (Sum.inr : Unit → ν ⊕ Unit))
    exact ⟨E0, H0, h⟩
  let π : S' ≃ₜ S :=
    { toFun := fun x => ⟨_, x.2.1⟩
      invFun := fun y => ⟨Sum.elim y.1 fun _ => κ, y.2, rfl⟩
      left_inv := fun x => Subtype.ext (funext fun i => by rcases i with k | u; exacts [rfl, (show x.1 (.inr ()) = κ from x.2.2).symm])
      right_inv := fun y => rfl
      continuous_toFun := Continuous.subtype_mk (f := fun x : S' => fun k => x.1 (.inl k)) (continuous_pi fun k => (continuous_apply (Sum.inl k : ν ⊕ Unit)).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
        rcases i with k | u
        · exact (continuous_apply k).comp continuous_subtype_val
        · exact continuous_const) _ }
  let act : MulAction G S' :=
    { smul := fun g x => π.symm (g • π x)
      one_smul := fun x => by show π.symm ((1 : G) • π x) = x; rw [one_smul, π.symm_apply_apply]
      mul_smul := fun g h x => by show π.symm ((g * h) • π x) = π.symm (g • π (π.symm (h • π x))); rw [π.apply_symm_apply, mul_smul] }
  have kr : PT4.G.Reg (Subtype.val : S' → ν ⊕ Unit → ℝ) (fun _ => κ) := ⟨X (.inr ()), 1, fun x => ⟨by simp, by rw [aeval_X, map_one, div_one]; exact (show x.1 (.inr ()) = κ from x.2.2).symm⟩⟩
  refine ⟨S', act, π, b, fun g i => ?_, kr, fun g y => π.apply_symm_apply _, fun y k => rfl, fun y => y.2.2⟩
  rcases i with k | u
  · obtain ⟨p, q, h⟩ := hG g k
    refine ⟨rename .inl p, rename .inl q, fun x => ?_⟩
    rw [aeval_rename, aeval_rename]
    exact h (π x)
  · exact kr

end NamelessShapes.Fields

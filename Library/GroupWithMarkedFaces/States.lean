/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.States

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 2.2. Written from the Lean proof.

state_ex'. Each g acts by a basic map: with finitely many further continuous functions its graph is a basic set. Take as new coordinates of y the coordinates of all points hy, h in G, the further functions of each g at each point hy, and one constant coordinate for each given algebraic number; one real algebraic number is a basic set in the line. The image is the set of the points whose coordinates for each pair (g, h) belong to the graph of g. It is an intersection of finitely many basic sets, so it is basic. The map to the image is a homeomorphism, because it is continuous and its inverse forgets coordinates. An element of G permutes the new coordinates, so it acts by regular maps.
reg_back. Put the new coordinates in the place of the old ones in the two polynomials of the quotient.

=== STATEMENTS
* state_ex' : Let the finite group G act by basic maps on a basic set S, and let finitely many real algebraic numbers be given. There is an equivariant homeomorphism from S to a basic set on which each element of G acts by regular maps and on which each given number is the value of a constant coordinate, such that each old coordinate is one of the new coordinates.
* reg_back : A function that is regular in the old coordinates of S is regular in the new coordinates.
-/

/-! # Group with marked faces: states

An extract: this file holds only a part of the declarations of a larger file. -/

open Module MvPolynomial

namespace PT4.Gf

open PT4.Fp PT4.Syd

section

variable {G ν κ : Type} [Group G] [Finite G] [Finite ν] [Finite κ] {S : Set (ν → ℝ)} [MulAction G S]

theorem state_ex' (hS : PT4.G.Basic S) (hG : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (c : κ → ℝ) (hc : ∀ k, IsAlgebraic ℚ (c k)) :
    ∃ (st : Type) (_ : Fintype st) (E0 H0 : Finset (MvPolynomial st ℚ)) (_ : MulAction G (PT4.Ari.Basic E0 H0)) (Ψ : S ≃ₜ PT4.Ari.Basic E0 H0),
      (∀ (g : G) y, Ψ (g • y) = g • Ψ y) ∧ (∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) ∧ (∀ k, Reg E0 H0 fun _ => c k) ∧ ∃ ι : ν → st, ∀ x n, (Ψ.symm x).1 n = x.1 (ι n) := by
  classical
  choose gc κ' fκ e ec B using hG
  let st : Type := (G × ν) ⊕ ((Σ p : G × G, κ' p.1) ⊕ κ)
  let F : S → st → ℝ := fun y => Sum.elim (fun p => (p.1 • y : S).1 p.2) (Sum.elim (fun q => e q.1.1 (q.1.2 • y) q.2) c)
  let u : ∀ p : G × G, ν ⊕ (κ' p.1 ⊕ ν) → st := fun p => Sum.elim (fun n => .inl (p.2, n)) (Sum.elim (fun k => .inr (.inl ⟨p, k⟩)) fun n => .inl (p.1 * p.2, n))
  have b1 : PT4.G.Basic {x : st → ℝ | ∀ p : G × G, x ∈ {x : st → ℝ | (fun n => x (u p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e p.1 y) (p.1 • y : S).1) : ν ⊕ (κ' p.1 ⊕ ν) → ℝ)}} :=
    PT4.Equi.Basic.iInter fun p => PT4.Equi.Basic.pull (B p.1) (u p)
  have b2 : PT4.G.Basic {x : st → ℝ | ∀ k : κ, x ∈ {x : st → ℝ | (fun _ : Unit => x (.inr (.inr k))) ∈ {z : Unit → ℝ | z () = c k}}} :=
    PT4.Equi.Basic.iInter fun k => PT4.Equi.Basic.pull (pt_basic (hc k)) fun _ => (.inr (.inr k) : st)
  have Fm : ∀ x : st → ℝ, (∀ p : G × G, (fun n => x (u p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e p.1 y) (p.1 • y : S).1) : ν ⊕ (κ' p.1 ⊕ ν) → ℝ)) → (∀ k, x (.inr (.inr k)) = c k) →
      ∃ h : (fun n => x (.inl (1, n))) ∈ S, x = F ⟨_, h⟩ := fun x h1 h2 => by
    choose y hy using h1
    have a1 : ∀ p n, (y p).1 n = x (.inl (p.2, n)) := fun p n => congrFun (hy p) (.inl n)
    have a2 : ∀ p k, e p.1 (y p) k = x (.inr (.inl ⟨p, k⟩)) := fun p k => congrFun (hy p) (.inr (.inl k))
    have a3 : ∀ p n, (p.1 • y p : S).1 n = x (.inl (p.1 * p.2, n)) := fun p n => congrFun (hy p) (.inr (.inr n))
    have m : (fun n => x (.inl (1, n))) ∈ S := by
      have : (fun n => x (.inl (1, n))) = (y (1, 1)).1 := funext fun n => (a1 (1, 1) n).symm
      rw [this]; exact (y (1, 1)).2
    refine ⟨m, ?_⟩
    have y1 : ∀ g, y (g, 1) = ⟨_, m⟩ := fun g => Subtype.ext (funext fun n => a1 (g, 1) n)
    have yh : ∀ g h, y (g, h) = h • (⟨_, m⟩ : S) := fun g h => Subtype.ext (funext fun n => by
      rw [← y1 h]
      have h3 : (h • y (h, 1) : S).1 n = x (.inl (h * 1, n)) := a3 (h, 1) n
      rw [h3, mul_one]; exact a1 (g, h) n)
    funext i
    rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, k⟩ | k
    · show x (.inl (h, n)) = (h • (⟨_, m⟩ : S)).1 n; rw [← yh 1 h]; exact (a1 (1, h) n).symm
    · show _ = e g (h • (⟨_, m⟩ : S)) k; rw [← yh g h]; exact (a2 (g, h) k).symm
    · exact h2 k
  obtain ⟨E0, H0, hB⟩ := PT4.Equi.Basic.inter b1 b2
  have mem : ∀ x : st → ℝ, x ∈ PT4.Ari.Basic E0 H0 ↔ (∀ p : G × G, (fun n => x (u p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e p.1 y) (p.1 • y : S).1) : ν ⊕ (κ' p.1 ⊕ ν) → ℝ)) ∧ ∀ k, x (.inr (.inr k)) = c k := fun x =>
    (Set.ext_iff.1 hB x).symm
  have FF : ∀ y, F y ∈ PT4.Ari.Basic E0 H0 := fun y => (mem _).2 ⟨fun p => ⟨p.2 • y, funext fun n => by
    rcases n with n | k | n
    · rfl
    · rfl
    · show (p.1 • p.2 • y : S).1 n = ((p.1 * p.2) • y : S).1 n; rw [mul_smul]⟩, fun k => rfl⟩
  have Fc : Continuous F := continuous_pi fun i => by
    rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, k⟩ | k
    · exact (continuous_apply n).comp (gc h)
    · exact (continuous_apply k).comp ((ec g).comp (continuous_induced_rng.2 (gc h)))
    · exact continuous_const
  let Ψ : S ≃ₜ PT4.Ari.Basic E0 H0 :=
    { toFun := fun y => ⟨F y, FF y⟩
      invFun := fun x => ⟨fun n => x.1 (.inl (1, n)), (Fm x.1 ((mem _).1 x.2).1 ((mem _).1 x.2).2).choose⟩
      left_inv := fun y => Subtype.ext (funext fun n => by show (1 • y : S).1 n = _; rw [one_smul])
      right_inv := fun x => Subtype.ext (Fm x.1 ((mem _).1 x.2).1 ((mem _).1 x.2).2).choose_spec.symm
      continuous_toFun := Continuous.subtype_mk Fc _
      continuous_invFun := Continuous.subtype_mk (f := fun x : PT4.Ari.Basic E0 H0 => fun n => x.1 (.inl (1, n))) (continuous_pi fun n => (continuous_apply (Sum.inl (1, n) : st)).comp continuous_subtype_val) _ }
  let act : MulAction G (PT4.Ari.Basic E0 H0) :=
    { smul := fun g x => Ψ (g • Ψ.symm x)
      one_smul := fun x => by show Ψ (1 • Ψ.symm x) = x; rw [one_smul, Ψ.apply_symm_apply]
      mul_smul := fun g h x => by show Ψ ((g * h) • Ψ.symm x) = Ψ (g • Ψ.symm (Ψ (h • Ψ.symm x))); rw [Ψ.symm_apply_apply, mul_smul] }
  have fst : Fintype st := Fintype.ofFinite _
  have act_d : ∀ (g : G) (x : PT4.Ari.Basic E0 H0), g • x = Ψ (g • Ψ.symm x) := fun g x => rfl
  refine ⟨st, fst, E0, H0, act, Ψ, fun g y => by rw [act_d, Ψ.symm_apply_apply], fun g i => ?_, fun k => ?_, fun n => .inl (1, n), fun x n => rfl⟩
  · have hx : ∀ x : PT4.Ari.Basic E0 H0, F (Ψ.symm x) = x.1 := fun x => congrArg Subtype.val (Ψ.apply_symm_apply x)
    rcases i with ⟨h, n⟩ | ⟨⟨g', h⟩, k⟩ | k
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inl (h, n))) = fun x => x.1 (.inl (h * g, n)) := funext fun x => by
        rw [← hx x]; show (h • g • Ψ.symm x : S).1 n = ((h * g) • Ψ.symm x : S).1 n; rw [mul_smul]
      rw [this]; exact Reg.coord _
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inr (.inl ⟨(g', h), k⟩))) = fun x => x.1 (.inr (.inl ⟨(g', h * g), k⟩)) := funext fun x => by
        rw [← hx x]; show e g' (h • g • Ψ.symm x) k = e g' ((h * g) • Ψ.symm x) k; rw [mul_smul]
      rw [this]; exact Reg.coord _
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inr (.inr k))) = fun x => x.1 (.inr (.inr k)) := funext fun x => by
        rw [← hx x]; rfl
      rw [this]; exact Reg.coord _
  · have : (fun _ : PT4.Ari.Basic E0 H0 => c k) = fun x => x.1 (.inr (.inr k)) := funext fun x => (((mem _).1 x.2).2 k).symm
    rw [this]; exact Reg.coord _

end

/-- a regular function of the old state is a regular function of the new state -/
theorem reg_back {ν st : Type} {S : Set (ν → ℝ)} {E0 H0 : Finset (MvPolynomial st ℚ)} {ψ : PT4.Ari.Basic E0 H0 → S} {ι : ν → st} (h : ∀ x n, (ψ x).1 n = x.1 (ι n)) {f : S → ℝ} (hf : PT4.G.Reg (Subtype.val : S → ν → ℝ) f) :
    Reg E0 H0 fun x => f (ψ x) := by
  obtain ⟨p, q, k⟩ := hf
  have e : ∀ x (p : MvPolynomial ν ℚ), PT4.Ari.ev x.1 (rename ι p) = aeval (ψ x).1 p := fun x p => by
    show aeval x.1 (rename ι p) = _
    rw [aeval_rename]; congr 1; exact congrArg _ (funext fun n => (h x n).symm)
  exact ⟨rename ι p, rename ι q, fun x => by rw [e, e]; exact k _⟩

end PT4.Gf

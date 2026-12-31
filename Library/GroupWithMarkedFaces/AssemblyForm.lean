/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Assembly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Theorem D. Written from the Lean proof.

asmT. The theorem on names gives names of the corners, edges and facets with an action of the group. Divide each vertex vector by its first coordinate. The coordinates of the points of S are used as the numbers that the slopes show; they are injective and determine the topology. Then asmB gives the polytopes. For a facet without a special corner take as marked vertices all vertices on it. This set is closed under the facets, and the form of the facet itself is at no corner. This is the condition of the last claim of asmB.

=== STATEMENTS
* asmT : The assembly theorem for an open family of polytopes over S with simple special corners G x Q, a connected graph of these corners, positive first coordinates and an action of G through the isometries, such that an element that takes a special corner to a neighbour fixes no point of S. The conclusion is that of asmB, and each facet without a special corner becomes a face of the new polytope with the same vertices.
-/

/-! # Group with marked faces: assembly form

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp

open PT4.Jc.Ns (GoodTablesN)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv)

variable {D : ℕ} {G Q A Φ ν st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [Fintype ν] [Fintype st] [MulAction G A] [MulAction G Φ]
  {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)]

/-- AN OPEN FAMILY THAT MOVES WITH THE STATE -/
structure GTop (T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (x : Basic E0 H0 → A ⊕ (G × Q) → EV (D + 2)) (l : Basic E0 H0 → Φ → EV (D + 2)) (Z : Φ → A ⊕ (G × Q) → Prop) : Prop where
  top : TopFam E0 H0 x l Z
  act : GAct Z
  xg : ∀ (g : G) y V, x (g • y) (av g V) = T g (x y V)
  lg : ∀ (g : G) y f z, l (g • y) (g • f) ⬝ᵥ T g z = l y f ⬝ᵥ z
  p0 : ∀ y V, 0 < x y V 0
  nf : ∀ (g : G) v, Edg Z v (sh g v) → ∀ y : Basic E0 H0, g • y ≠ y

variable {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {x : Basic E0 H0 → A ⊕ (G × Q) → EV (D + 2)} {l : Basic E0 H0 → Φ → EV (D + 2)} {Z : Φ → A ⊕ (G × Q) → Prop} (TF : GTop T x l Z)
  (ne : (Basic E0 H0).Nonempty) (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z)) (h0 : ∀ g z, T g z 0 = z 0) {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j) (zi : Function.Injective ze)
  (zc : ∀ (Z : Type) [TopologicalSpace Z] (f : Z → Basic E0 H0), (∀ j, Continuous fun z => ze (f z) j) → Continuous f)

include TF ne ar Tr hT h0 zr zi zc in
/-- THE POLYTOPES over an open family that moves with the state -/
theorem asmT [Nontrivial Q] (hD : 2 ≤ D) (GT : GoodTablesN D) (N0 : ℕ) : ∃ (V : Type) (_ : Fintype V) (w : Basic E0 H0 → V → Fin (D + 1) → ℝ) (pm : G →* Equiv.Perm V) (e : A → V),
    N0 < Fintype.card V ∧ Function.Injective pm ∧ (∀ y, PU6.IsPolytope (w y)) ∧ (∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl V)) ∧
    (∀ y (W : V → Fin (D + 1) → ℝ), PU6.IsCombIso (w y) W (Equiv.refl V) → ∃! y', PU6.IsProjIso (w y') W (Equiv.refl V)) ∧ (∀ V' k, Reg E0 H0 fun y => w y V' k) ∧
    (∀ g y V', T g (Fin.cons 1 (w y V')) = Fin.cons 1 (w (g • y) (pm g V'))) ∧
    (∀ (Z' : Type) [TopologicalSpace Z'] (W : Z' → V → Fin (D + 1) → ℝ) (f : Z' → Basic E0 H0), (∀ a k, Continuous fun z => W z a k) → (∀ z, PU6.IsProjIso (w (f z)) (W z) (Equiv.refl V)) → Continuous f) ∧
    (∀ y (β : Equiv.Perm V), PU6.IsCombIso (w y) (w y) β → ∃ g, β = pm g) ∧
    Function.Injective e ∧ (∀ g b, e (g • b) = pm g (e b)) ∧ (∀ y b, (Fin.cons 1 (w y (e b)) : EV (D + 2)) = (x y (.inl b) 0)⁻¹ • x y (.inl b)) ∧
    ∀ k, (∀ v, ¬ Z k (.inr v)) → ∀ y, PU6.IsFace (w y) (e '' {a | Z k (.inl a)}) := by
  classical
  let y0 : Basic E0 H0 := ⟨_, ne.some_mem⟩
  have P := TF.top.pol
  have tab := TF.top.tab
  obtain ⟨L, _, _, J, _, C, neL, CH, CZ, g1, g2, g3, orb, col, ee⟩ := namesG (D := D) TF.act TF.top.P1 (fun g g' hg => by
      obtain ⟨f1, a1, a2, a3⟩ := edge_facets (P y0) (g := .inr g) (g' := .inr g') (by simp only [tab]; exact TF.top.P1 g) (fun k => hg.1 (Sum.inr.inj k)) (by simp only [tab]; exact hg.2)
      simp only [tab, ne_eq] at a1 a2 a3
      exact ⟨f1, a1, a2, a3⟩)
    (fun u u' h => by
      obtain ⟨c, hc⟩ := (P y0).kv u (x y0 u') fun f hf => by rw [tab] at hf ⊢; exact h f hf
      exact (P y0).iv u u' c hc) TF.top.P2.1 TF.top.P2.2
  let s : EV (D + 2) := Pi.single 0 1
  have sv : ∀ z, s ⬝ᵥ z = z 0 := s0_dot
  have sp : ∀ y v, 0 < s ⬝ᵥ x y v := fun y v => by rw [sv]; exact TF.p0 y v
  let X : Basic E0 H0 → A ⊕ (G × Q) → EV (D + 2) := fun y v => (s ⬝ᵥ x y v)⁻¹ • x y v
  have Xv : ∀ y t v, t ⬝ᵥ X y v = (s ⬝ᵥ x y v)⁻¹ * (t ⬝ᵥ x y v) := fun y t v => by rw [dotProduct_smul, smul_eq_mul]
  have Xn : ∀ y f v, 0 ≤ l y f ⬝ᵥ X y v ∧ (l y f ⬝ᵥ X y v = 0 ↔ Z f v) := fun y f v => by
    rw [Xv]; exact ⟨mul_nonneg (inv_pos.2 (sp y v)).le ((P y).nn f v), by rw [mul_eq_zero, or_iff_right (inv_pos.2 (sp y v)).ne', tab]⟩
  have Xk : ∀ y v z (c : ℝ), z = c • x y v → z = (c * (s ⬝ᵥ x y v)) • X y v := fun y v z c h => by rw [h, smul_smul, mul_assoc, mul_inv_cancel₀ (sp y v).ne', mul_one]
  have Xs : ∀ y v, s ⬝ᵥ X y v = 1 := fun y v => by rw [Xv, inv_mul_cancel₀ (sp y v).ne']
  have R0 : ∀ y, RlzJ C (l y) s (fun v => X y (.inr v)) fun a => X y (.inl a) := fun y => by
    refine ⟨fun n v => ⟨(Xn y n _).1, (Xn y n _).2.trans (CH v n)⟩, fun v z hz => ?_, fun v => Xs y _, fun n a => ⟨(Xn y n _).1, (Xn y n _).2.trans (CZ n a).symm⟩, fun a => Xs y _, fun a z hz => ?_, fun n hn z hz => ?_, (P y).jf, fun z hz => ?_⟩
    · obtain ⟨c, hc⟩ := (P y).kv (.inr v) z fun f hf => by rw [tab, CH] at hf; obtain ⟨m, rfl⟩ := hf; exact hz m
      exact ⟨_, Xk _ _ _ _ hc⟩
    · obtain ⟨c, hc⟩ := TF.top.P3 y a z fun f h1 ⟨g, h2⟩ => hz f ((CZ f a).2 h1) (by obtain ⟨m, hm⟩ := (CH g f).1 h2; exact ⟨g, m, hm⟩)
      exact ⟨_, Xk _ _ _ _ hc⟩
    · refine (P y).kf n z fun v hv => ?_
      rw [tab] at hv
      rcases v with a | v
      · have := hz a ((CZ n a).2 hv)
        rw [Xv] at this; exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 (sp y _)).ne'
      · obtain ⟨m, hm⟩ := (CH v n).1 hv; exact absurd hm (hn v m)
    · obtain ⟨c, c0, hc⟩ := (P y).comp z hz
      refine ⟨fun v => c (.inr v) * (s ⬝ᵥ x y (.inr v)), fun a => c (.inl a) * (s ⬝ᵥ x y (.inl a)), fun v => mul_nonneg (c0 _) (sp y _).le, fun a => mul_nonneg (c0 _) (sp y _).le, ?_⟩
      refine hc.trans ?_
      rw [Fintype.sum_sum_type]
      refine (add_comm _ _).trans ?_
      exact congrArg₂ _ (Finset.sum_congr rfl fun v _ => Xk y _ _ _ rfl) (Finset.sum_congr rfl fun a _ => Xk y _ _ _ rfl)
  have Xr : ∀ v a, Reg E0 H0 fun y => X y v a := fun v a => (Reg.inv (Reg.dot (reg_single 0) (TF.top.xr v)) fun y => (sp y v).ne').mul (TF.top.xr v a)
  have XG : ∀ (g : G) y V, X (g • y) (av g V) = T g (X y V) := fun g y V => by
    show (s ⬝ᵥ x (g • y) (av g V))⁻¹ • x (g • y) (av g V) = T g ((s ⬝ᵥ x y V)⁻¹ • x y V)
    rw [TF.xg, map_smul, sv, sv, h0]
  have GE : GEq T l s (fun y v => X y (.inr v)) (fun y a => X y (.inl a)) := ⟨TF.lg, fun g z => by rw [sv, sv, h0], fun g y v => XG g y (.inr v), fun g y a => XG g y (.inl a)⟩
  have GN : GNam C := ⟨g1, g2, g3, orb, col⟩
  obtain ⟨V, fV, w, pm, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ := asmB GN ne ar GE TF.top.lr (fun v => Xr _) (fun b => Xr _) Tr hT R0 zr zi zc (fun g l h => TF.nf g (C.e0 l) (by rw [h]; exact ee l)) hD GT N0
  refine ⟨V, fV, w, pm, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, fun y b => ?_, fun k hk y => b4 _ (fun b hb => (CZ k b).1 (hb k fun a ha => (CZ k a).2 ha)) (fun v => ⟨k, fun a ha => (CZ k a).2 ha, fun m hm => hk v ((CH v k).2 ⟨m, hm⟩)⟩) y⟩
  rw [b3]; show (s ⬝ᵥ _)⁻¹ • _ = _; rw [sv]

end PT4.Gf

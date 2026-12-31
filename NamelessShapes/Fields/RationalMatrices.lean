/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Fields.HyperplaneElements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
to_fin. Number the coordinates by a bijection e of the finite set X with {1, .., d}. An action of G on R^X by linear maps becomes an action on R^d.
pair_rel. Let the linear map B fix each f with sum b_x f_x = 0. For two unit vectors u_i, u_j the vector b_j u_i - b_i u_j satisfies this equation. So b_j (B u_i - u_i) = b_i (B u_j - u_j).
regular_rep. Let |G| >= 3 and let X be the set of the elements of G that are not 1, with t further points. A function f on X gives the function f^ on G with f^(1) = 0 and f^(g) = f(g). Put (h f)(g) = f^(h^(-1) g) - f^(h^(-1)) for g in G, g not 1, and let h fix the values at the t further points. This is an action: (k f)^(g) = f^(k^(-1) g) - f^(k^(-1)) holds also for g = 1, so h(k f) = (h k) f. It is the space of the functions on G modulo the constants (the dual of the space U of the vectors with the sum 0). All entries of the matrices are 0, 1 or -1.
Let h be not 1, p = h^(-1), and suppose that h fixes the hyperplane sum b_x f_x = 0. The vector h u_p - u_p has at y in G the value -1 for y not p and the value -2 for y = p. For x not 1 and not p the vector h u_x - u_x has at y the value [y = h x] - [y = x]. There is such an x because |G| >= 3. By pair_rel at y = x: b_x = b_p. At y = h x: b_x c = b_p with c = -1 or c = -2. So b_x = b_p = 0. For one of the t further points q the vector h u_q - u_q is 0, so pair_rel at y = p gives -2 b_q = 0. So b = 0, a contradiction. The value -2 at p shows also that h does not act as 1.
sign_rep. Let chi_1, .., chi_d be homomorphisms from G to {1, -1} such that for each g that is not 1 at least two of the numbers chi_i(g) are -1. Let g multiply the i-th coordinate by chi_i(g). If g is not 1 and chi_i(g) = chi_j(g) = -1, i not j, then by pair_rel -2 b_j u_i = -2 b_i u_j, so b_i = b_j = 0. So u_i is in the hyperplane, but g u_i = -u_i.
small_group. For |G| >= 3 use regular_rep with t = d - |G| + 1. For |G| = 2 use sign_rep with all chi_i the isomorphism to {1, -1}. For |G| = 1 use the identity.
sign_group. For G = {1,-1}^r and d = r + 1 let chi_i(u) = u_i for i <= r and let the last one be the product u_1 .. u_r. The product of all r + 1 values is 1, so the number of the values -1 is even, and for u not 1 it is not 0.

=== STATEMENTS
* small_group : Let G be a finite group and d >= 4, |G| <= d + 1. There is an injective homomorphism from G to the invertible linear maps of R^d such that the entries of all matrices are in each subfield of R and no element of G fixes each point of a hyperplane, except 1.
* sign_group : The same for G = {1,-1}^r and d = r + 1.
-/

/-! # Fields of realization with a group: matrices with rational entries -/

open Module

namespace NamelessShapes.Fields

/-- An action of G on R^X by linear maps B(g) gives a homomorphism A from G to the invertible linear maps of R^d if e numbers the elements of X. Hand proof: A(g) f = B(g)(f ∘ e) ∘ e⁻¹. -/
theorem to_fin {G X : Type} [Group G] {d : ℕ} (e : X ≃ Fin d) (B : G → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (h1 : ∀ f, B 1 f = f) (hm : ∀ g h f, B (g * h) f = B g (B h f)) :
    ∃ A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), ∀ g f i, A g f i = B g (fun x => f (e x)) (e.symm i) := by
  let E : (Fin d → ℝ) ≃ₗ[ℝ] (X → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  let ρ : G →* Module.End ℝ (Fin d → ℝ) :=
    { toFun := fun g => E.symm.toLinearMap ∘ₗ B g ∘ₗ E.toLinearMap
      map_one' := LinearMap.ext fun f => by show E.symm (B 1 (E f)) = f; rw [h1, E.symm_apply_apply]
      map_mul' := fun g h => LinearMap.ext fun f => by
        show E.symm (B (g * h) (E f)) = E.symm (B g (E (E.symm (B h (E f))))); rw [E.apply_symm_apply, hm] }
  exact ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin d → ℝ)).toMonoidHom.comp ρ.toHomUnits, fun g f i => rfl⟩

/-- If B fixes each f with ∑ b_x f_x = 0, then b_j (B u_i - u_i) = b_i (B u_j - u_j) for the unit vectors. Hand proof: B fixes b_j u_i - b_i u_j. -/
theorem pair_rel {X : Type} [Fintype X] [DecidableEq X] {B : (X → ℝ) →ₗ[ℝ] (X → ℝ)} {b : X → ℝ} (h : ∀ f, ∑ x, b x * f x = 0 → B f = f) (i j y : X) :
    b j * (B (Pi.single i 1) y - (Pi.single i 1 : X → ℝ) y) = b i * (B (Pi.single j 1) y - (Pi.single j 1 : X → ℝ) y) := by
  have h1 := h (b j • Pi.single i 1 - b i • Pi.single j 1) (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_comm])
  have h2 := congrFun h1 y
  rw [map_sub, map_smul, map_smul] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
  linarith

/-- If A(g) fixes each point of a hyperplane of R^d, then B(g) fixes each point of a hyperplane of R^X. Hand proof: number the coefficients of the linear form by e. -/
theorem fixes_back {G X : Type} [Group G] [Fintype X] {d : ℕ} (e : X ≃ Fin d) {B : G → (X → ℝ) →ₗ[ℝ] (X → ℝ)} {A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))}
    (hA : ∀ g f i, A g f i = B g (fun x => f (e x)) (e.symm i)) {g : G} (h : FixesHyperplane (A g)) : ∃ b : X → ℝ, b ≠ 0 ∧ ∀ f, ∑ x, b x * f x = 0 → B g f = f := by
  obtain ⟨-, a, a0, ha⟩ := h
  refine ⟨fun x => a (e x), fun q => a0 (funext fun i => ?_), fun f hf => funext fun x => ?_⟩
  · have := congrFun q (e.symm i); simpa using this
  · have h1 := ha (fun i => f (e.symm i)) (by rw [← hf, ← e.sum_comp]; exact Finset.sum_congr rfl fun x _ => by rw [e.symm_apply_apply])
    have h2 := congrFun h1 (e x)
    rw [hA] at h2
    simpa using h2

section regular

variable {G : Type} [Group G] {T : Type}

open Classical in
/-- the function on G with the value 0 at 1 -/
noncomputable def ex0 (f : {g : G // g ≠ 1} ⊕ T → ℝ) (g : G) : ℝ := if h : g = 1 then 0 else f (.inl ⟨g, h⟩)

/-- The function on G has the value 0 at 1. Hand proof: the definition. -/
theorem ex0_one (f : {g : G // g ≠ 1} ⊕ T → ℝ) : ex0 f 1 = 0 := by unfold ex0; rw [dite_eq_left rfl]

/-- At g ≠ 1 the function on G has the given value. Hand proof: the definition. -/
theorem ex0_ne (f : {g : G // g ≠ 1} ⊕ T → ℝ) {g : G} (h : g ≠ 1) : ex0 f g = f (.inl ⟨g, h⟩) := by unfold ex0; rw [dite_eq_right h]

/-- the action of h on the functions on G modulo the constants, and the identity at the points of T -/
noncomputable def actR (h : G) : ({g : G // g ≠ 1} ⊕ T → ℝ) →ₗ[ℝ] ({g : G // g ≠ 1} ⊕ T → ℝ) where
  toFun f := Sum.elim (fun x => ex0 f (h⁻¹ * x.1) - ex0 f h⁻¹) fun q => f (.inr q)
  map_add' f f' := by
    have e : ∀ g, ex0 (f + f') g = ex0 f g + ex0 f' g := fun g => by unfold ex0; split_ifs <;> simp
    funext x; rcases x with x | q
    · show ex0 (f + f') _ - ex0 (f + f') _ = (ex0 f _ - ex0 f _) + (ex0 f' _ - ex0 f' _); rw [e, e]; ring
    · rfl
  map_smul' c f := by
    have e : ∀ g, ex0 (c • f) g = c * ex0 f g := fun g => by unfold ex0; split_ifs <;> simp
    funext x; rcases x with x | q
    · show ex0 (c • f) _ - ex0 (c • f) _ = c * (ex0 f _ - ex0 f _); rw [e, e]; ring
    · rfl

/-- The value of h f at an element y ≠ 1 of G is f^(h⁻¹ y) - f^(h⁻¹). Hand proof: the definition. -/
theorem actR_inl (h : G) (f : {g : G // g ≠ 1} ⊕ T → ℝ) (x) : actR h f (.inl x) = ex0 f (h⁻¹ * x.1) - ex0 f h⁻¹ := rfl

/-- The value of h f at a further point is that of f. Hand proof: the definition. -/
theorem actR_inr (h : G) (f : {g : G // g ≠ 1} ⊕ T → ℝ) (q) : actR h f (.inr q) = f (.inr q) := rfl

/-- The formula (h f)^(g) = f^(h⁻¹ g) - f^(h⁻¹) holds for all g in G. Hand proof: for g = 1 both sides are 0; for g ≠ 1 it is the definition. -/
theorem ex0_act (h : G) (f : {g : G // g ≠ 1} ⊕ T → ℝ) (g : G) : ex0 (actR h f) g = ex0 f (h⁻¹ * g) - ex0 f h⁻¹ := by
  by_cases q : g = 1
  · rw [q, ex0_one, mul_one, sub_self]
  · rw [ex0_ne _ q, actR_inl]

/-- The element 1 acts as the identity. Hand proof: f^(1 y) - f^(1) = f(y) - 0. -/
theorem actR_one (f : {g : G // g ≠ 1} ⊕ T → ℝ) : actR 1 f = f := by
  funext x; rcases x with x | q
  · rw [actR_inl, inv_one, one_mul, ex0_one, sub_zero, ex0_ne _ x.2]
  · rfl

/-- The action of g h is that of h and then that of g. Hand proof: (h f)^(g⁻¹ y) - (h f)^(g⁻¹) = f^(h⁻¹ g⁻¹ y) - f^(h⁻¹ g⁻¹) by `ex0_act`. -/
theorem actR_mul (g h : G) (f : {g : G // g ≠ 1} ⊕ T → ℝ) : actR (g * h) f = actR g (actR h f) := by
  funext x; rcases x with x | q
  · rw [actR_inl, actR_inl, ex0_act, ex0_act, mul_inv_rev, mul_assoc]; ring
  · rfl

open Classical in
/-- Let h ≠ 1 and p = h⁻¹. The value of h u_p - u_p at p is -2, and at the other elements y ≠ 1 of G it is -1. Hand proof: u_p^(h⁻¹ y) = 0 because y ≠ 1, u_p^(h⁻¹) = 1, and u_p(y) is 1 for y = p and 0 else. -/
theorem val_p {h : G} (h1 : h ≠ 1) (y : {g : G // g ≠ 1}) :
    actR (T := T) h (Pi.single (.inl ⟨h⁻¹, inv_ne_one.2 h1⟩) 1) (.inl y) - (Pi.single (.inl ⟨h⁻¹, inv_ne_one.2 h1⟩) 1 : {g : G // g ≠ 1} ⊕ T → ℝ) (.inl y) = if y.1 = h⁻¹ then -2 else -1 := by
  have a1 : ex0 (Pi.single (.inl ⟨h⁻¹, inv_ne_one.2 h1⟩) 1 : {g : G // g ≠ 1} ⊕ T → ℝ) (h⁻¹ * y.1) = 0 := by
    by_cases q : h⁻¹ * y.1 = 1
    · rw [q, ex0_one]
    · rw [ex0_ne _ q, Pi.single_eq_of_ne]
      intro e
      have : h⁻¹ * y.1 = h⁻¹ := congrArg Subtype.val (Sum.inl_injective e)
      exact y.2 (mul_eq_left.1 this)
  rw [actR_inl, a1, ex0_ne _ (inv_ne_one.2 h1), Pi.single_eq_same]
  split_ifs with q
  · rw [show y = ⟨h⁻¹, inv_ne_one.2 h1⟩ from Subtype.ext q, Pi.single_eq_same]; norm_num
  · rw [Pi.single_eq_of_ne fun e => q (congrArg Subtype.val (Sum.inl_injective e))]; norm_num

open Classical in
/-- Let x ≠ 1 and x ≠ h⁻¹. The value of h u_x - u_x at y is [y = h x] - [y = x]. Hand proof: u_x^(h⁻¹ y) is 1 if y = h x and 0 else, and u_x^(h⁻¹) = 0. -/
theorem val_x {h : G} {x : {g : G // g ≠ 1}} (hx : x.1 ≠ h⁻¹) (y : {g : G // g ≠ 1}) :
    actR (T := T) h (Pi.single (.inl x) 1) (.inl y) - (Pi.single (.inl x) 1 : {g : G // g ≠ 1} ⊕ T → ℝ) (.inl y) = (if y.1 = h * x.1 then 1 else 0) - if y.1 = x.1 then 1 else 0 := by
  have v : ∀ g : G, ex0 (Pi.single (.inl x) 1 : {g : G // g ≠ 1} ⊕ T → ℝ) g = if g = x.1 then 1 else 0 := fun g => by
    by_cases q : g = 1
    · rw [q, ex0_one, ite_eq_right fun e => x.2 e.symm]
    · rw [ex0_ne _ q, Pi.single_apply]
      refine if_congr ⟨fun e => congrArg Subtype.val (Sum.inl_injective e), fun e => congrArg Sum.inl (Subtype.ext e)⟩ rfl rfl
  have w : (Pi.single (.inl x) 1 : {g : G // g ≠ 1} ⊕ T → ℝ) (.inl y) = if y.1 = x.1 then 1 else 0 := by rw [← v, ex0_ne _ y.2]
  have z : (if h⁻¹ = x.1 then (1 : ℝ) else 0) = 0 := ite_eq_right fun e => hx e.symm
  rw [actR_inl, v, v, w, z, sub_zero]
  congr 1
  exact if_congr inv_mul_eq_iff_eq_mul rfl rfl

/-- NO ELEMENT FIXES A HYPERPLANE. Let |G| ≥ 3 and h ≠ 1. If h fixes each f with ∑ b_x f_x = 0, then b = 0. Hand proof: `pair_rel` at the elements h⁻¹, x and h x; see the top of the file. -/
theorem regular_no_hyper [Finite G] [Fintype ({g : G // g ≠ 1} ⊕ T)] (h3 : 3 ≤ Nat.card G) {h : G} (h1 : h ≠ 1) {b : {g : G // g ≠ 1} ⊕ T → ℝ} (hb : ∀ f, ∑ x, b x * f x = 0 → actR h f = f) : b = 0 := by
  classical
  have := Fintype.ofFinite G
  let p : {g : G // g ≠ 1} := ⟨h⁻¹, inv_ne_one.2 h1⟩
  have key : ∀ x : {g : G // g ≠ 1}, x.1 ≠ h⁻¹ → b (.inl x) = 0 ∧ b (.inl p) = 0 := fun x hx => by
    have hn : h * x.1 ≠ 1 := fun e => hx (eq_inv_of_mul_eq_one_right e)
    have nx : h * x.1 ≠ x.1 := fun e => h1 (mul_eq_right.1 e)
    have e1 := pair_rel hb (.inl p) (.inl x) (.inl x)
    have e2 := pair_rel hb (.inl p) (.inl x) (.inl ⟨h * x.1, hn⟩)
    rw [val_p h1, val_x hx, ite_eq_right hx, ite_eq_right nx.symm, ite_eq_left rfl] at e1
    rw [val_p h1, val_x hx, ite_eq_left rfl, ite_eq_right nx] at e2
    have e3 : b (.inl x) = b (.inl p) := by linarith
    split_ifs at e2 <;> constructor <;> linarith
  obtain ⟨x, hx1, hx2⟩ : ∃ x : G, x ≠ 1 ∧ x ≠ h⁻¹ := by
    by_contra q
    push Not at q
    have h4 : (Finset.univ : Finset G) ⊆ {1, h⁻¹} := fun x _ => by
      by_cases e : x = 1
      · rw [e]; simp
      · rw [q x e]; simp
    have h5 := (Finset.card_le_card h4).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h5
    omega
  have bp := (key ⟨x, hx1⟩ hx2).2
  funext z; rcases z with z | q
  · by_cases e : z.1 = h⁻¹
    · rw [show z = p from Subtype.ext e]; exact bp
    · exact (key z e).1
  · have e1 := pair_rel hb (.inl p) (.inr q) (.inl p)
    rw [val_p h1, ite_eq_left rfl, bp, zero_mul] at e1
    show b (.inr q) = 0
    linarith

end regular

/-- A GROUP OF DIAGONAL MATRICES. Let χ_1, .., χ_d be homomorphisms from G to {1, -1} such that for each g ≠ 1 at least two of the numbers χ_i(g) are -1. Then G is isomorphic to a group of diagonal matrices with the entries 1 and -1 in which no element fixes each point of a hyperplane, except 1. Hand proof: `pair_rel` for the two coordinates with the sign -1. -/
theorem sign_rep {G : Type} [Group G] {d : ℕ} (χ : Fin d → G →* ℤˣ) (h : ∀ g, g ≠ 1 → ∃ i j, i ≠ j ∧ χ i g = -1 ∧ χ j g = -1) :
    ∃ A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), Function.Injective A ∧ (∀ (K : Subfield ℝ) g k i, A g (Pi.single k 1) i ∈ K) ∧ ∀ g, ¬ FixesHyperplane (A g) := by
  classical
  let B : G → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := fun g =>
    { toFun := fun f i => ((χ i g : ℤ) : ℝ) * f i
      map_add' := fun f f' => funext fun i => mul_add _ _ _
      map_smul' := fun c f => funext fun i => by show _ * (c * f i) = c * (_ * f i); ring }
  have Bv : ∀ g f i, B g f i = ((χ i g : ℤ) : ℝ) * f i := fun g f i => rfl
  obtain ⟨A, hA⟩ := to_fin (Equiv.refl (Fin d)) B (fun f => funext fun i => by rw [Bv, map_one]; simp) fun g k f => funext fun i => by rw [Bv, Bv, Bv, map_mul]; push_cast; ring
  have Av : ∀ g f i, A g f i = ((χ i g : ℤ) : ℝ) * f i := fun g f i => hA g f i
  have ne : ∀ g, g ≠ 1 → ∀ i, χ i g = -1 → A g (Pi.single i 1) ≠ Pi.single i 1 := fun g _ i hi e => by
    have := congrFun e i
    rw [Av, hi, Pi.single_eq_same] at this
    norm_num at this
  refine ⟨A, (injective_iff_map_eq_one A).2 fun g hg => ?_, fun K g k i => ?_, fun g hg => ?_⟩
  · by_contra q
    obtain ⟨i, j, -, hi, -⟩ := h g q
    exact ne g q i hi (by rw [hg]; rfl)
  · rw [Av]
    refine mul_mem (intCast_mem K _) ?_
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  · have g1 : g ≠ 1 := fun e => hg.1 (by rw [e, map_one])
    obtain ⟨i, j, ij, hi, hj⟩ := h g g1
    obtain ⟨b, b0, hb⟩ := fixes_back (Equiv.refl (Fin d)) hA hg
    have e1 := pair_rel hb i j i
    rw [Bv, Bv, hi, Pi.single_eq_same, Pi.single_eq_of_ne ij] at e1
    have bj : b j = 0 := by push_cast at e1; linarith
    have e2 := pair_rel hb j i j
    rw [Bv, Bv, hj, Pi.single_eq_same, Pi.single_eq_of_ne ij.symm] at e2
    have bi : b i = 0 := by push_cast at e2; linarith
    have h1 := hb (Pi.single i 1) (by simp [Pi.single_apply, bi])
    have h2 := congrFun h1 i
    rw [Bv, hi, Pi.single_eq_same] at h2
    norm_num at h2

/-- THE REGULAR REPRESENTATION WITHOUT THE CONSTANTS. Let |G| ≥ 3 and |G| ≤ d + 1. Then G is isomorphic to a group of d × d matrices with entries 0, 1 and -1 in which no element fixes each point of a hyperplane, except 1. Hand proof: the functions on G modulo the constants, with d - |G| + 1 fixed coordinates; see the top of the file. -/
theorem regular_rep (G : Type) [Group G] [Finite G] {d : ℕ} (h3 : 3 ≤ Nat.card G) (hd : Nat.card G ≤ d + 1) :
    ∃ A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), Function.Injective A ∧ (∀ (K : Subfield ℝ) g k i, A g (Pi.single k 1) i ∈ K) ∧ ∀ g, ¬ FixesHyperplane (A g) := by
  classical
  have := Fintype.ofFinite G
  let X : Type := {g : G // g ≠ 1} ⊕ Fin (d + 1 - Nat.card G)
  have cX : Fintype.card X = d := by
    show Fintype.card ({g : G // g ≠ 1} ⊕ Fin (d + 1 - Nat.card G)) = d
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    omega
  let e : X ≃ Fin d := Fintype.equivFinOfCardEq cX
  obtain ⟨A, hA⟩ := to_fin e (fun g : G => actR (T := Fin (d + 1 - Nat.card G)) g) actR_one actR_mul
  refine ⟨A, (injective_iff_map_eq_one A).2 fun g hg => ?_, fun K g k i => ?_, fun g hg => ?_⟩
  · by_contra q
    let p : {g : G // g ≠ 1} := ⟨g⁻¹, inv_ne_one.2 q⟩
    have h1 := val_p (T := Fin (d + 1 - Nat.card G)) q p
    have h2 : ∀ f : X → ℝ, actR g f = f := fun f => funext fun x => by
      have h4 := hA g (fun i => f (e.symm i)) (e x)
      rw [hg] at h4
      simpa using h4.symm
    rw [ite_eq_left rfl, h2, sub_self] at h1
    norm_num at h1
  · rw [hA]
    have s : ∀ x : X, (fun x => (Pi.single k 1 : Fin d → ℝ) (e x)) x ∈ K := fun x => by
      show (Pi.single k 1 : Fin d → ℝ) (e x) ∈ K
      rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have t : ∀ y : G, ex0 (T := Fin (d + 1 - Nat.card G)) (fun x => (Pi.single k 1 : Fin d → ℝ) (e x)) y ∈ K := fun y => by
      by_cases q : y = 1
      · rw [q, ex0_one]; exact zero_mem _
      · rw [ex0_ne _ q]; exact s _
    rcases e.symm i with x | q
    · rw [actR_inl]; exact sub_mem (t _) (t _)
    · rw [actR_inr]; exact s _
  · have g1 : g ≠ 1 := fun q => hg.1 (by rw [q, map_one])
    obtain ⟨b, b0, hb⟩ := fixes_back e hA hg
    exact b0 (regular_no_hyper h3 g1 hb)

/-- EVERY GROUP WITH AT MOST d + 1 ELEMENTS. Let d ≥ 4 and let G be a finite group with |G| ≤ d + 1. Then G is isomorphic to a group of d × d matrices with entries in each subfield of R in which no element fixes each point of a hyperplane, except 1. Hand proof: `regular_rep` for |G| ≥ 3; the matrices 1 and -1 for |G| = 2; the identity for |G| = 1. -/
theorem small_group (G : Type) [Group G] [Finite G] {d : ℕ} (h4 : 4 ≤ d) (hd : Nat.card G ≤ d + 1) :
    ∃ A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), Function.Injective A ∧ (∀ (K : Subfield ℝ) g k i, A g (Pi.single k 1) i ∈ K) ∧ ∀ g, ¬ FixesHyperplane (A g) := by
  by_cases h3 : 3 ≤ Nat.card G
  · exact regular_rep G h3 hd
  have pos : 0 < Nat.card G := Nat.card_pos
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have i01 : i0 ≠ i1 := fun e => absurd (congrArg Fin.val e) zero_ne_one
  by_cases h2 : Nat.card G = 2
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have c2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
    let σ : G ≃* ℤˣ := mulEquivOfPrimeCardEq h2 c2
    refine sign_rep (fun _ => σ.toMonoidHom) fun g hg => ?_
    have h5 : σ g = -1 := (Int.units_eq_one_or (σ g)).resolve_left fun e => hg (by rwa [map_eq_one_iff σ σ.injective] at e)
    exact ⟨i0, i1, i01, h5, h5⟩
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by omega)).1
    exact sign_rep (fun _ => 1) fun g hg => (hg (Subsingleton.elim _ _)).elim

/-- THE GROUP {1,-1}^r. It is isomorphic to a group of diagonal matrices of size r + 1 with the entries 1 and -1 and with the determinant 1, and no element of it fixes each point of a hyperplane, except 1. Hand proof: the last sign is the product of the others, so the number of the signs -1 is even. -/
theorem sign_group (r : ℕ) :
    ∃ A : (Fin r → ℤˣ) →* ((Fin (r + 1) → ℝ) ≃ₗ[ℝ] (Fin (r + 1) → ℝ)), Function.Injective A ∧ (∀ (K : Subfield ℝ) g k i, A g (Pi.single k 1) i ∈ K) ∧ ∀ g, ¬ FixesHyperplane (A g) := by
  classical
  let χ : Fin (r + 1) → (Fin r → ℤˣ) →* ℤˣ := Fin.cons { toFun := fun u => ∏ i, u i, map_one' := by simp, map_mul' := fun a b => Finset.prod_mul_distrib } fun i => Pi.evalMonoidHom (fun _ : Fin r => ℤˣ) i
  have χ0 : ∀ u, χ 0 u = ∏ i, u i := fun u => rfl
  have χs : ∀ i u, χ (Fin.succ i) u = u i := fun i u => rfl
  refine sign_rep χ fun u hu => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have hi : u i = -1 := (Int.units_eq_one_or (u i)).resolve_left hi
  rcases Int.units_eq_one_or (∏ i, u i) with h | h
  · obtain ⟨j, ji, hj⟩ : ∃ j, j ≠ i ∧ u j = -1 := by
      by_contra q
      push Not at q
      have h1 : ∏ j, u j = u i := Finset.prod_eq_single i (fun j _ hj => (Int.units_eq_one_or (u j)).resolve_right (q j hj)) fun h => (h (Finset.mem_univ i)).elim
      rw [h, hi] at h1
      exact absurd h1 (by decide)
    exact ⟨Fin.succ j, Fin.succ i, fun e => ji (Fin.succ_injective _ e), hj, hi⟩
  · exact ⟨0, Fin.succ i, (Fin.succ_ne_zero i).symm, (χ0 u).trans h, hi⟩

end NamelessShapes.Fields

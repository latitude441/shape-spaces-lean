/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Fields.FieldsWithGroup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
theorem_F. Let S' be the set of the points (y, kappa), y in S (`times_point`). It is basic, G acts on it by regular maps, kappa is a coordinate, and the projection pi to S is an equivariant homeomorphism that forgets a coordinate. A point of S' is fixed by g only if its image in S is. Apply `fields_with_marks` to S' and to the families F_j(pi(y')), and put Theta = pi after Theta', W(y) = W'(y, kappa).
(1), (2) These clauses are those of `fields_with_marks`.
(3) The coordinates of Theta(class of w) and the number kappa are the coordinates of Theta'(class of w), so they are regular in w. The coordinates of W(y) are regular functions of the point (y, kappa).
(4) If w has coordinates in L, then so have Theta(class of w) and kappa, because a quotient of polynomials with rational coefficients maps L to L. Conversely, let kappa and the coordinates of y = Theta(c) be in L. Then W(y) has coordinates in L, and it is in the class c. If w and w0 have the same class without names, then Theta(class of w0) = g Theta(class of w) for some g in G (`cls₀_eq_iff`), and g is regular on S, so the coordinates of these two points generate the same field.
(5) Let kappa be regular on S. Then the coordinates of (y, kappa) are regular functions of y, and so are those of W(y).

=== STATEMENTS
* IsRegularOfRealization v f : f(w) is one quotient of two polynomials with rational coefficients in the coordinates of the realization w of v, and the denominator has no zero.
* theorem_F : Let d >= 4, let kappa be a real algebraic number, and let the finite group G act on R^d faithfully by linear maps whose matrices have entries in K = Q(kappa). Let G act by regular maps on a non-empty basic set S such that no element of G that fixes each point of a hyperplane (except 1) fixes a point of S. Let J, Phi_j and F_j(y) be as in Theorem D, with coordinates of the F_j(y) that are regular on S. Then for each N there are a d-polytope v with more than N vertices, an isomorphism s from G to Aut(v), a homeomorphism Theta from the shape space with names to S, realizations W(y) and pairwise disjoint lists e_j with:
(1) Theta(s(g)c) = g Theta(c), W(y) is in the class of y, and the linear map g takes the vertex a of W(y) to the vertex s(g)a of W(gy);
(2) e_(hj) = s(h) e_j, in each realization w the list e_j is a marked face with the shape F_j(Theta(class of w)), and a linear map that keeps the line of each vector (1, w_a) is a multiple of the identity;
(3) the coordinates of Theta(class of w) and the number kappa are regular functions of w, and the coordinates of W(y) are regular functions of the point (y, kappa);
(4) for each subfield L of R and each realization w0: the class of w0 has a realization with all coordinates in L if and only if kappa and all coordinates of y = Theta(class of w0) are in L; the same holds for the class without names; and the coordinates of gy are in L if and only if those of y are;
(5) if the constant kappa is a regular function on S, then Theta is regular in both directions.
This is Theorem 4.3 of the paper. There the matrices have entries in a real number field K = Q(kappa_1); here the number kappa = kappa_1 is given.
The clauses (1) and (2) are (i) to (iv) of the print, (3) is (a), (4) is (b) and (5) is (c). `theorem_4_3_print` in `PrintedSolution.lean` has the printed form.
Reader verdict: `theorem_F` SAME as Theorem 4.3; clause (iv) says more, because it is for all linear maps.
-/

/-! # Fields of realization with a group: Theorem 4.3 -/

open Module Set MvPolynomial

namespace NamelessShapes.Fields

open NamelessShapes.Challenge NamelessShapes.RegularMaps NamelessShapes.Reflections NamelessShapes.Solution

/-- `f w` is a regular function of the realization `w` of `v`: one quotient of two polynomials with rational coefficients in the coordinates of `w` whose denominator has no zero on the realizations. -/
def IsRegularOfRealization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : Realization v → ℝ) : Prop :=
  ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
    f w = aeval (fun a : V × Fin d => w.1 a.1 a.2) p / aeval (fun a : V × Fin d => w.1 a.1 a.2) q

/-- **Theorem 4.3.** Let `d ≥ 4`, let `κ` be a real algebraic number, and let the finite group `G` act faithfully on `ℝ^d` by matrices with entries in `K = ℚ(κ)` and by regular maps on a non-empty basic set `S`, such that no element of `G` other than `1` that fixes each point of a hyperplane fixes a point of `S`. Let `F_j`, `j ∈ J`, be marked faces as in Theorem D, with coordinates that are regular on `S`. For each `N` there are `P`, `s`, `Θ`, `W`, `e_j` as in Theorem D, for the matrices of `G` in the place of isometries, such that: `Θ([w])` and `κ` are regular functions of `w`, and `W(y)` is a regular function of `(y, κ)`; the class `Θ⁻¹(y)`, with and without names, has a realization over a subfield `L` of `ℝ` if and only if `K(y) ⊆ L`, and `K(gy) = K(y)`; and if `κ` is regular on `S`, then `Θ` is regular in both directions.
Hand proof: `fields_with_marks` for the set of the points `(y, κ)`; the details are at the top of the file. -/
theorem theorem_F {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty)
    (hG : ∀ (g : G) k, Challenge.IsRegular fun y : S => (g • y : S).1 k)
    (hr : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hrd : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧
      -- (1)
      ((∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧ (∀ y, Θ (cls (W y)) = y) ∧
        ∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
      -- (2)
      ((∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
        (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ NamesDetermine v) ∧
      -- (3)
      ((∀ k, IsRegularOfRealization v fun w => (Θ (cls w)).1 k) ∧ IsRegularOfRealization v (fun _ => κ) ∧
        ∀ a k, ∃ p q : MvPolynomial (ν ⊕ Unit) ℚ, ∀ y : S, aeval (Sum.elim y.1 fun _ => κ) q ≠ 0 ∧ (W y).1 a k = aeval (Sum.elim y.1 fun _ => κ) p / aeval (Sum.elim y.1 fun _ => κ) q) ∧
      -- (4)
      (∀ L : Subfield ℝ, (∀ w₀ : Realization v, (∃ w : Realization v, cls w = cls w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
        (∀ w₀ : Realization v, (∃ w : Realization v, cls₀ w = cls₀ w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
        ∀ (g : G) (y : S), (∀ k, (g • y : S).1 k ∈ L) ↔ ∀ k, y.1 k ∈ L) ∧
      -- (5)
      ((Challenge.IsRegular fun _ : S => κ) → IsRegularBothWays Θ) := by
  obtain ⟨S', act, π, hS', hG', kS', πe, πk, kk⟩ := times_point (S := S) hS hG hκ
  have pull : ∀ f : S → ℝ, Challenge.IsRegular f → Challenge.IsRegular fun y' : S' => f (π y') := by
    rintro f ⟨p, q, h⟩
    refine ⟨rename .inl p, rename .inl q, fun x => ?_⟩
    rw [aeval_rename, aeval_rename, show (x.1 ∘ Sum.inl : ν → ℝ) = (π x).1 from funext fun k => (πk x k).symm]
    exact h (π x)
  have hn' : S'.Nonempty := by obtain ⟨y, hy⟩ := hn; exact ⟨_, (π.symm ⟨y, hy⟩).2⟩
  have co : ∀ y : S, (π.symm y).1 = Sum.elim y.1 fun _ => κ := fun y => funext fun i => by
    rcases i with k | u
    · rw [← πk, π.apply_symm_apply]; rfl
    · exact kk _
  have πs : ∀ (g : G) (y : S), g • π.symm y = π.symm (g • y) := fun g y => π.injective (by rw [πe, π.apply_symm_apply, π.apply_symm_apply])
  obtain ⟨V, fV, v, s, Θ', W', e, h1, h2, h3, ⟨h4, h5, h6, h7⟩, h8, h9, h10, h11⟩ := fields_with_marks hd G κ A hA hK (ν ⊕ Unit) S' hS' hn' hG' kS'
    (fun g h y' e => hr g h (π y') (by rw [← πe, e])) J free I r φ hrd hφ (fun j y' => F j (π y')) (fun j i a => pull _ (hF j i a)) eI er
    (fun h j y' i a => by have := eF h j (π y') i a; rwa [← πe] at this) N
  let Θ : ShapeSpace v ≃ₜ S := Θ'.trans π
  have Θl : ∀ c k, (Θ c).1 k = (Θ' c).1 (.inl k) := fun c k => πk _ k
  have eqv : ∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w) := fun g w w' h => by
    show π (Θ' (cls w')) = g • π (Θ' (cls w)); rw [h7 g w w' h, πe]
  have gL : ∀ (L : Subfield ℝ) (g : G) (y : S), (∀ k, y.1 k ∈ L) → ∀ k, (g • y : S).1 k ∈ L := fun L g y h k => PT4.G.Reg.mem (hG g k) L (x := y) h
  have fld : ∀ (L : Subfield ℝ) (w₀ : Realization v), (∃ w : Realization v, cls w = cls w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L := fun L w₀ => by
    refine (PT4.G.Biregular.fields (Θ := Θ'.toEquiv) h3 (cls w₀) L).trans ⟨fun h => ⟨?_, fun k => by rw [Θl]; exact h (.inl k)⟩, ?_⟩
    · rw [← kk (Θ' (cls w₀))]; exact h (.inr ())
    · rintro ⟨h12, h13⟩ (k | u)
      · have := h13 k; rwa [Θl] at this
      · show (Θ' (cls w₀)).1 (.inr ()) ∈ L; rw [kk]; exact h12
  refine ⟨V, fV, v, s, Θ, fun y => W' (π.symm y), e, h1, h2, ⟨eqv, fun y => ?_, fun g y a => ?_⟩, ⟨h8, h9, h10, h11⟩, ⟨fun k => ?_, ?_, fun a k => ?_⟩, fun L => ⟨fld L, fun w₀ => ⟨?_, fun h => ?_⟩, fun g y => ⟨fun h => ?_, gL L g y⟩⟩, fun kS => ⟨fun k => ?_, fun y => W' (π.symm y), fun y => ?_, fun a k => ?_⟩⟩
  · show π (Θ' (cls (W' (π.symm y)))) = y; rw [h4, π.apply_symm_apply]
  · show A g ((W' (π.symm y)).1 a) = (W' (π.symm (g • y))).1 _; rw [h6, πs]
  · obtain ⟨p, q, h⟩ := h3.1 (.inl k)
    exact ⟨p, q, fun w => ⟨(h w).1, (Θl _ _).trans (h w).2⟩⟩
  · obtain ⟨p, q, h⟩ := h3.1 (.inr ())
    exact ⟨p, q, fun w => ⟨(h w).1, (kk _).symm.trans (h w).2⟩⟩
  · obtain ⟨p, q, h⟩ := h5 a k
    refine ⟨p, q, fun y => ?_⟩
    have := h (π.symm y)
    rwa [co] at this
  · rintro ⟨w, hw, hL⟩
    obtain ⟨h12, h13⟩ := (fld L w).1 ⟨w, rfl, hL⟩
    obtain ⟨g, hg⟩ := cls₀_eq_iff s Θ.toEquiv eqv w w₀ (((no_names_equivalence v).eqvGen_iff).1 (Quot.eqvGen_exact hw))
    have hg : g • Θ (cls w) = Θ (cls w₀) := hg
    exact ⟨h12, by rw [← hg]; exact gL L g _ h13⟩
  · obtain ⟨w, hw, hL⟩ := (fld L w₀).2 h
    exact ⟨w, (Quot.sound (by obtain h := ((names_equivalence v).eqvGen_iff).1 (Quot.eqvGen_exact hw); exact ⟨Equiv.refl V, h⟩)), hL⟩
  · have := gL L g⁻¹ _ h; rwa [inv_smul_smul] at this
  · obtain ⟨p, q, h⟩ := h3.1 (.inl k)
    exact ⟨p, q, fun w => ⟨(h w).1, (Θl _ _).trans (h w).2⟩⟩
  · refine Θ.injective (Eq.trans ?_ (Θ.apply_symm_apply y).symm)
    show π (Θ' (cls (W' (π.symm y)))) = y; rw [h4, π.apply_symm_apply]
  · obtain ⟨p, q, h⟩ := h5 a k
    have P := PT4.Topo.alg_reg (Subtype.val : S → ν → ℝ)
    have c : ∀ i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (π.symm y).1 i := fun i => by
      rcases i with k | u
      · have e : (fun y : S => (π.symm y).1 (.inl k)) = fun y => y.1 k := funext fun y => by rw [co]; rfl
        rw [e]; exact PT4.G.reg_coord _ k
      · have e : (fun y : S => (π.symm y).1 (.inr u)) = fun _ => κ := funext fun y => kk _
        rw [e]; exact kS
    have e : (fun y : S => (W' (π.symm y)).1 a k) = fun y => aeval (π.symm y).1 p / aeval (π.symm y).1 q := funext fun y => (h (π.symm y)).2
    show PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (W' (π.symm y)).1 a k
    rw [e]; exact P.div (PT4.Gf.alg_ev P c p) (PT4.Gf.alg_ev P c q) fun y => (h (π.symm y)).1

end NamelessShapes.Fields

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Main
public import Library.NamelessSpacesExact.Main
public import Library.SymmetryExactClasses.AffineMaps
public import Library.SymmetryExactAnyDim.Main
public import Library.ClassParity.Main
public import Library.MirrorCompactAnyDim.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: nameless intro

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G Set Topology

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Syd (Ed pE IsMirror NoFix)

open PT4.Grp (combAut)

namespace PL.N1

section forget

variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ)

/-- the action of Aut(P) on the classes: (σ w)_(σ a) = w_a -/
noncomputable instance clsAct : MulAction (combAut v) (Cls v) where
  smul σ := Quotient.map' (s₁ := setoid v) (s₂ := setoid v) (PT4.Cor.rn σ) fun _ _ h => cl_eq.1 (PT4.Cor.rn_cl σ (cl_eq.2 h))
  one_smul c := by
    obtain ⟨w, rfl⟩ := cl_surj c
    exact congrArg cl (PT4.Cor.rn_one w)
  mul_smul σ τ c := by
    obtain ⟨w, rfl⟩ := cl_surj c
    exact congrArg cl (PT4.Cor.rn_mul σ τ w).symm

variable {v}

theorem smul_cl (σ : combAut v) (w : PT4.G.Real v) : σ • cl w = cl (PT4.Cor.rn σ w) := rfl

/--
SOURCE. for each polytope P the identity of Real(P) induces a homeomorphism M(P)/Aut(P) → M_0(P).
HAND PROOF. Let w, w' be realizations of P and β a bijection of the names with A ŵ_a = c_a ŵ'_β(a), A linear and bijective, c_a > 0. A takes the faces of the cone over w to the faces of the cone over w', so β is an automorphism of the face lattice and w' ~ βw. Conversely w and βw are equivalent without names for each automorphism β. So "equivalent without names" is the relation "the classes with names are in one orbit of Aut(P)". Both spaces are quotients of Real(P) by this relation, and a quotient formed in two steps has the same topology. In Lean the two maps are continuous by the universal property of the quotient.
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. `combAut v` is Aut(P), a subgroup of the permutations of the names; `clsAct` is the action (σw)_(σa) = w_a on the classes, and `smul_cont` says that each element acts by a continuous map. The clause "induced by the identity" is the last clause: the orbit of the class of w goes to the class without names of w. The Lean statement does not ask that v is a polytope: this is more general. -/
theorem lem_forget : ∃ H : MulAction.orbitRel.Quotient (combAut v) (Cls v) ≃ₜ Cls0 v, ∀ w : PT4.G.Real v, H (Quotient.mk _ (cl w)) = cl0 w := by
  obtain ⟨Θ₀, h⟩ := PT4.Cor.names_forgotten (S := Cls v) (MulEquiv.refl (combAut v)) (Homeomorph.refl _) fun g w w' h => by
    show cl w' = g • cl w
    rw [smul_cl]
    exact congrArg cl (Subtype.ext (funext fun a => by
      have := h (g.1.symm a)
      rw [PT4.Cor.rn_apply', ← this]; simp))
  let e : MulAction.orbitRel.Quotient (combAut v) (Cls v) ≃ₜ PT4.Cor.Orb (combAut v) (Cls v) :=
    { toFun := Quotient.lift (s := MulAction.orbitRel _ _) (fun c => Quot.mk _ c) fun a b hab => by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
        exact (Quot.sound ⟨g, hg⟩).symm
      invFun := Quot.lift (fun c => Quotient.mk (MulAction.orbitRel _ _) c) fun a b ⟨g, hg⟩ => (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)).symm
      left_inv := fun x => by obtain ⟨c, rfl⟩ := Quotient.exists_rep x; rfl
      right_inv := fun x => by obtain ⟨c, rfl⟩ := Quot.exists_rep x; rfl
      continuous_toFun := Continuous.quotient_lift continuous_quot_mk _
      continuous_invFun := continuous_quot_lift _ continuous_quotient_mk' }
  refine ⟨e.trans Θ₀.symm, fun w => ?_⟩
  show Θ₀.symm (Quot.mk _ (cl w)) = cl0 w
  rw [Homeomorph.symm_apply_eq, h]; rfl

end forget

/-! ## 1. Theorem A (spaces without names) -/
/--
SOURCE. (i) a non-empty set X given by equations, strict inequalities and k weak inequalities over Q is M_0(P) for a d-polytope P with more than N vertices, for each d ≥ max(4, k+1); (ii) the same for |K| - |L|, dim K ≤ n, d ≥ max(4, n+1); (iii) each M_0(P) is locally compact and homeomorphic to a bounded semialgebraic set over Q that is open in its closure; (iv) the non-empty spaces M_0(P) are up to homeomorphism the non-empty spaces |K| - |L|.
HAND PROOF. (i) S = {(x,z) : f_i(x) = 0, h_j(x) > 0, z_i² = g_i(x)} is basic, G = {1,-1}^k acts on it by the signs of the z_i, and q ↦ diag(q_1, .., q_k, q_1 ⋯ q_k, 1, .., 1) is an injective homomorphism into O(d) without a reflection. Theorem D gives P with M_0(P) = S/G, and S/G → X, (x,z) ↦ x, is a continuous proper bijection. (ii) |K| - |L| is given by σ_1 = 1, the products over the non-faces = 0, the n weak inequalities σ_2 ≥ 0, .., σ_(n+1) ≥ 0 and one strict inequality; use (i). (iii) M_0(P) = S/A for the basic model S of M(P) and A = Aut(P); the coefficients of the product over α in A of t - Σ u_i (αy)_i separate the orbits, and this map is a homeomorphism onto a semialgebraic set that is open in its closure; then x ↦ x/√(1+|x|²) makes it bounded. (iv) Triangulate the closure of the set of (iii) by the theorem of Lojasiewicz; the part outside the set is a closed union of open simplices, so it is |L|. The other direction is (ii). this file proves the translations.
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. The four parts are the four clauses. (i): E and P are the finite lists of the f_i and h_j, g the k weak inequalities. (ii): `Cx` is a finite simplicial complex on a finite set of names, `Sp` its space in R^ι; dim K ≤ n is "each face has at most n+1 elements"; the empty complex is allowed. (iii): `SemiAlg` is a finite union of basic sets over Q; "open in its closure" is T = closure T ∩ U with U open. The dimension d is any number, 0 too. (iv) has the hypothesis `PT4.Cor.Lojasiewicz`, the cited theorem S. Lojasiewicz, Triangulation of semi-analytic sets, Ann. Scuola Norm. Sup. Pisa (3) 18 (1964), Theorem 3, p. 464, in the form for one bounded semialgebraic set; it is a named hypothesis and not an axiom. Parts (i)-(iii) have no cited hypothesis. -/
theorem thm_C :
    (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
      X = {x | (∀ f ∈ E, MvPolynomial.aeval x f = 0) ∧ (∀ j, 0 ≤ MvPolynomial.aeval x (g j)) ∧ ∀ h ∈ P, 0 < MvPolynomial.aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ X)) ∧
    (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), PT4.Cor.Cx K → PT4.Cor.Cx L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → PT4.Cor.Sp K ≠ PT4.Cor.Sp L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (Cls0 v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), PT4.Sa.SemiAlg T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = _root_.closure T ∩ U) ∧ Nonempty (Cls0 v ≃ₜ T)) ∧
    (PT4.Cor.Lojasiewicz → ∀ (X : Type) [TopologicalSpace X] [Nonempty X], (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ Cls0 v)) ↔
      ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), PT4.Cor.Cx K ∧ PT4.Cor.Cx L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n k E P g X rfl hX d hd N
    exact PT4.Cor.weak_systems d k ((le_max_left _ _).trans hd) ((le_max_right _ _).trans hd) (Fin n) E g P hX N
  · intro n ι _ K L hK hL hLK hn hne d hd N
    refine PT4.Cor.complex_spaces d n ((le_max_left _ _).trans hd) ((le_max_right _ _).trans hd) ι K L hK hL hLK hn ?_ N
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hne (h.antisymm fun x ⟨a, b, F, hF, c⟩ => ⟨a, b, F, hLK hF, c⟩)
  · intro d V _ v hv
    refine ⟨PT4.Cor.nameless_spaces_exact.1 d V v hv, ?_⟩
    obtain ⟨κ, f, T, a, b, c, H⟩ := PT4.Cor.nameless_sets d V v hv
    refine ⟨κ, f, T, a, c, ?_, H⟩
    obtain ⟨U, hU, h⟩ := isLocallyClosed_iff_isOpen_coborder.1 b |> fun h => (⟨coborder T, h, coborder_inter_closure.symm⟩ : ∃ U, IsOpen U ∧ T = U ∩ _root_.closure T)
    exact ⟨U, hU, by rw [inter_comm]; exact h⟩
  · intro L3 X _ _
    rw [← PT4.Cor.nameless_spaces L3 X]
    exact ⟨fun ⟨d, V, f, v, a, ⟨H⟩⟩ => ⟨d, V, f, v, a, ⟨H.symm⟩⟩, fun ⟨d, V, f, v, a, ⟨H⟩⟩ => ⟨d, V, f, v, a, ⟨H.symm⟩⟩⟩

/-! ## 2. Theorem B (stars) -/
/-- T_m: m copies of [0,1) with the points 0 identified, with the quotient topology -/
def TmRel (m : ℕ) (p q : Fin m × Ico (0 : ℝ) 1) : Prop := p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)

abbrev Tm (m : ℕ) : Type := Quot (TmRel m)

/-- the leg number i -/
noncomputable def leg {m : ℕ} (p : Fin m × Ico (0 : ℝ) 1) : PT4.Spc.Star m :=
  ⟨Pi.single p.1 (p.2 : ℝ), fun i => by
    by_cases h : i = p.1
    · subst h; rw [Pi.single_eq_same]; exact p.2.2
    · rw [Pi.single_eq_of_ne h]; simp, fun i j h => by
    by_cases h1 : i = p.1
    · rw [Pi.single_eq_of_ne (show j ≠ p.1 from fun h2 => h (h1.trans h2.symm)), mul_zero]
    · rw [Pi.single_eq_of_ne h1, zero_mul]⟩

theorem leg_eq {m : ℕ} (p q : Fin m × Ico (0 : ℝ) 1) : leg p = leg q ↔ TmRel m p q := by
  constructor
  · intro h
    have h' : (Pi.single p.1 (p.2 : ℝ) : Fin m → ℝ) = Pi.single q.1 (q.2 : ℝ) := congrArg Subtype.val h
    by_cases e : p.1 = q.1
    · left
      refine Prod.ext e (Subtype.ext ?_)
      have := congrFun h' p.1
      rw [Pi.single_eq_same, e, Pi.single_eq_same] at this; exact this
    · right
      have h1 := congrFun h' p.1
      have h2 := congrFun h' q.1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne e] at h1
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm e)] at h2
      exact ⟨h1, h2.symm⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · refine Subtype.ext ?_
      show (Pi.single p.1 (p.2 : ℝ) : Fin m → ℝ) = Pi.single q.1 (q.2 : ℝ)
      rw [h1, h2, Pi.single_zero, Pi.single_zero]

theorem leg_surj {m : ℕ} (hm : 1 ≤ m) : Function.Surjective (leg (m := m)) := by
  rintro ⟨z, hz⟩
  by_cases h : ∃ i, z i ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨(i, ⟨z i, hz.1 i⟩), Subtype.ext (PT4.Spc.star_leg hz hi).symm⟩
  · push Not at h
    refine ⟨(⟨0, hm⟩, ⟨0, le_rfl, one_pos⟩), Subtype.ext ?_⟩
    show (Pi.single _ (0 : ℝ) : Fin m → ℝ) = z
    rw [Pi.single_zero]; exact (funext h).symm

/-- the quotient T_m is the star in the coordinate axes that the file use -/
theorem tm_star {m : ℕ} (hm : 1 ≤ m) : Nonempty (Tm m ≃ₜ PT4.Spc.Star m) := by
  have cl : Continuous (leg (m := m)) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (continuous_single i).comp continuous_subtype_val
  -- a continuous inverse on the star: read the leg and the sum of the coordinates
  let f : Tm m → PT4.Spc.Star m := Quot.lift leg fun p q h => (leg_eq p q).2 h
  have fc : Continuous f := continuous_quot_lift _ cl
  have fb : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      obtain ⟨q, rfl⟩ := Quot.exists_rep y
      exact Quot.sound ((leg_eq p q).1 h)
    · intro z
      obtain ⟨p, hp⟩ := leg_surj hm z
      exact ⟨Quot.mk _ p, hp⟩
  -- closed: the star is the union of the closed legs
  have legc : IsClosedMap (leg (m := m)) := by
    intro C hC
    have e : leg '' C = ⋃ i : Fin m, (fun t : Ico (0 : ℝ) 1 => leg (i, t)) '' {t | (i, t) ∈ C} := by
      ext z; simp only [mem_image, mem_iUnion, mem_ofPred_eq, Prod.exists]
    rw [e]
    refine isClosed_iUnion_of_finite fun i => ?_
    have emb : IsClosedEmbedding fun t : Ico (0 : ℝ) 1 => (leg (i, t) : PT4.Spc.Star m) := by
      let r : PT4.Spc.Star m → Ico (0 : ℝ) 1 := fun z => ⟨z.1 i, z.2.1 i⟩
      have rc : Continuous r := ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      have li : Function.LeftInverse r fun t : Ico (0 : ℝ) 1 => (leg (i, t) : PT4.Spc.Star m) := fun t => Subtype.ext (by show (Pi.single i (t : ℝ) : Fin m → ℝ) i = t; simp)
      exact li.isClosedEmbedding rc (cl.comp (by fun_prop))
    exact emb.isClosedMap _ (hC.preimage (by fun_prop))
  have fcl : IsClosedMap f := by
    intro C hC
    have : f '' C = leg '' (Quot.mk _ ⁻¹' C) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨p, rfl⟩ := Quot.exists_rep x
        exact ⟨p, hx, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩
    rw [this]; exact legc _ (hC.preimage continuous_quot_mk)
  exact ⟨(Equiv.ofBijective f fb).toHomeomorphOfContinuousClosed fc fcl⟩

open MvPolynomial in
/-- T_m by one weak inequality -/
theorem star_sol (m : ℕ) : PT4.Spc.Star m = PT4.Cor.Sol (Finset.univ.image fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => (X p.1.1 * X p.1.2 : MvPolynomial (Fin m) ℚ)) (fun _ : Fin 1 => ∑ i, X i) (Finset.univ.image fun i => 1 - X i) := by
  classical
  ext z
  have k1 : (∀ f ∈ (Finset.univ.image fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => (X p.1.1 * X p.1.2 : MvPolynomial (Fin m) ℚ)), aeval z f = 0) ↔ ∀ i j, i ≠ j → z i * z j = 0 := by
    constructor
    · intro h i j hij
      have := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨(i, j), hij⟩ : {p : Fin m × Fin m // p.1 ≠ p.2})))
      simpa using this
    · intro h f hf
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
      simpa using h _ _ p.2
  have k2 : (∀ f ∈ (Finset.univ.image fun i => (1 - X i : MvPolynomial (Fin m) ℚ)), 0 < aeval z f) ↔ ∀ i, z i < 1 := by
    simp [Finset.mem_image]
  have k3 : aeval z (∑ i, X i : MvPolynomial (Fin m) ℚ) = ∑ i, z i := by simp
  have k4 : (∀ j : Fin 1, 0 ≤ aeval z ((fun _ : Fin 1 => (∑ i, X i : MvPolynomial (Fin m) ℚ)) j)) ↔ ∀ _ : Fin 1, 0 ≤ ∑ i, z i := forall_congr' fun _ => by rw [← k3]
  show (_ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [k1, k2, k4]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun _ => Finset.sum_nonneg fun i _ => (h1 i).1, fun i => (h1 i).2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ⟨?_, h3 i⟩, h1⟩
    by_cases h : z i = 0
    · exact h.ge
    · have h2 := h2 0
      rwa [Finset.sum_eq_single i (fun j _ hj => (mul_eq_zero.1 (h1 i j hj.symm)).resolve_left h) (fun q => absurd (Finset.mem_univ i) q)] at h2

/--
SOURCE. (i) for odd m no open subset of any M(P) is homeomorphic to the star T_m, and no M(P) is homeomorphic to [0,1]; (ii) for even m, each d ≥ 4 and each N some d-polytope with more than N vertices has M(P) = T_m; (iii) for each m, d ≥ 4, N there are such P, P' with M_0(P) = T_m and M_0(P') = [0,1].
HAND PROOF. (i) M(P) is a basic set S, open in a real algebraic set C. If U is open in S and homeomorphic to T_m, the point of U for the centre has a neighbourhood T_m in C, so its link has m points. The number of half-branches of a real algebraic set at a point is even, so m is even. The interval [0,1] has the open subset [0,1) = T_1. (ii) For m = 2k the set of k lines through 0 in the coordinate axes, cut with a bounded open cube, is basic and homeomorphic to T_2k; Theorem D with the trivial group gives P. (iii) T_m is the set of the z in R^m with z_i z_j = 0 (i ≠ j), z_i < 1 and Σ z_i ≥ 0: at most one coordinate is not 0, so the one weak inequality says that all are ≥ 0. Theorem A(i) with k = 1 gives P. The interval [0,1] has two weak inequalities, and d ≥ 4 ≥ 3. `tm_star` proves that the quotient T_m is the star in the axes, `star_sol` is the description by one weak inequality.
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. `Tm m` is literally m copies of [0,1) with the points 0 identified, with the quotient topology; m ≥ 1. "No open subset U of M(P) is homeomorphic to T_m" is `IsEmpty (U ≃ₜ Tm m)` for each open U and each dimension d. `Icc 0 1` is [0,1]. The four clauses are (i), the last sentence of (i), (ii) and (iii). -/
theorem thm_D (m : ℕ) (hm : 1 ≤ m) :
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (Cls v), IsOpen U → IsEmpty (U ≃ₜ Tm m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (Cls v ≃ₜ Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls v ≃ₜ Tm m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ, (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Tm m)) ∧
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Icc (0 : ℝ) 1)) := by
  obtain ⟨T⟩ := tm_star hm
  refine ⟨fun ho d V _ v hv U hU => ⟨fun H => ?_⟩, fun d V _ v hv => PT4.Spc.interval_not hv, fun he d hd N => ?_, fun d hd N => ⟨?_, ?_⟩⟩
  · have := PT4.Spc.cls_star hv (Subtype.val ∘ H.symm ∘ T.symm) (hU.isOpenEmbedding_subtypeVal.comp (H.symm.isOpenEmbedding.comp T.symm.isOpenEmbedding))
    exact Nat.not_even_iff_odd.2 ho this
  · obtain ⟨n, rfl⟩ := he
    let _ : MulAction Unit (PT4.Spc.Axes n) := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, -⟩ := PT4.Cor.abstract_group d hd Unit (1 : Unit →* _) (fun _ _ _ => rfl) (Fin n) (PT4.Spc.Axes n) (PT4.Spc.basic_axes n)
      ⟨fun _ => 0, fun i => by norm_num, fun i j _ => by norm_num⟩ (fun _ => PT4.Gf.idMap (PT4.Spc.basic_axes n)) N
    have e : n * 2 = n + n := by ring
    refine ⟨V, fV, v, h1, h2, ⟨Θ.trans ((PT4.Spc.axesHomeo n).trans ?_)⟩⟩
    rw [e]; exact T.symm
  · obtain ⟨V, fV, v, h1, h2, ⟨H⟩⟩ := PT4.Cor.weak_systems d 1 hd (by omega) (Fin m) _ _ _ (by rw [← star_sol]; exact ⟨fun _ => 0, fun i => by norm_num, fun i j _ => by norm_num⟩) N
    exact ⟨V, fV, v, h1, h2, ⟨H.trans ((Homeomorph.setCongr (star_sol m).symm).trans T.symm)⟩⟩
  · have e : (PT4.Cor.Sol (∅ : Finset (MvPolynomial Unit ℚ)) ![MvPolynomial.X (), 1 - MvPolynomial.X ()] ∅) = {x : Unit → ℝ | x () ∈ Icc (0 : ℝ) 1} := by
      ext x; simp [PT4.Cor.Sol, Fin.forall_fin_two]
    obtain ⟨V, fV, v, h1, h2, ⟨H⟩⟩ := PT4.Cor.weak_systems d 2 hd (by omega) Unit ∅ ![MvPolynomial.X (), 1 - MvPolynomial.X ()] ∅ (by rw [e]; exact ⟨fun _ => 0, by simp⟩) N
    refine ⟨V, fV, v, h1, h2, ⟨H.trans ((Homeomorph.setCongr e).trans ?_)⟩⟩
    exact (Homeomorph.funUnique Unit ℝ).subtype fun x => Iff.rfl

/-! ## 3. Corollary on the numbers of classes -/
/--
SOURCE. for 1 ≤ l ≤ k, N and d ≥ 4 there is a d-polytope with more than N vertices with exactly k classes with names and exactly l classes without names; no other pairs of finite numbers occur, in any dimension.
HAND PROOF. Let m = k - l + 1. The cyclic group of order m acts on S = {1, .., k} by a cyclic permutation of 1, .., m and fixes the other points; S is basic and the maps are polynomial by interpolation. The group is a group of rotations in O(2) ⊂ O(d-1). Theorem C gives a polytope with k classes with names and 1 + (k - m) = l classes without names. Conversely M(P) → M_0(P) is onto and M(P) is not empty.
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. The numbers of classes are `Nat.card`, with `Finite` as a separate claim, so that 0 for an infinite set does no harm. The second clause has no condition on d and N. -/
theorem cor_count :
    (∀ (d : ℕ), 4 ≤ d → ∀ (N k l : ℕ), 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Finite (Cls v) ∧ Nat.card (Cls0 v) = l ∧ Finite (Cls0 v)) ∧
    (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ, Finite (Cls v) → Nat.card (Cls v) = k → Nat.card (Cls0 v) = l → 1 ≤ l ∧ l ≤ k) := by
  constructor
  · intro d hd N k l h1 h2
    obtain ⟨V, f, v, a, b, ⟨c⟩, ⟨e⟩⟩ := PT4.Cor.class_numbers d hd N k l h1 h2
    exact ⟨V, f, v, a, b, by rw [Nat.card_congr c, Nat.card_fin], Finite.of_equiv _ c.symm, by rw [Nat.card_congr e, Nat.card_fin], Finite.of_equiv _ e.symm⟩
  · rintro d V _ v hv k l hf rfl rfl
    have : Finite (Cls0 v) := Finite.of_surjective (fun c : Cls v => Quotient.liftOn (s := setoid v) c (fun w => cl0 w) fun w w' hw => cl0_eq.2 ⟨_, hw⟩) fun c => by
      obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      exact ⟨cl w, rfl⟩
    exact PT4.Cor.class_numbers_only d V v hv _ _ ⟨Finite.equivFin _⟩ ⟨Finite.equivFin _⟩

/-! ## 4. Theorem C -/
/--
SOURCE. G finite, acting by basic maps on a non-empty basic set S, d ≥ 4, G isomorphic to a subgroup of O(d-1); this is so if d > |G|. For each N there are a d-polytope P with more than N vertices, an isomorphism s : G → Aut(P) and a homeomorphism Θ : M(P) → S with Θ(s(g)c) = gΘ(c), and Θ induces a homeomorphism M_0(P) → S/G.
HAND PROOF. For ϱ : G → O(d-1) injective let ϱ⁺(g) = diag(ϱ(g), det ϱ(g)) in O(d). It is injective and det ϱ⁺(g) = 1, so no ϱ⁺(g) is a reflection, and Theorem D with J empty gives P, s, Θ. By Lemma 2.1 Θ induces M_0(P) = M(P)/Aut(P) → S/G. If d > |G|, the regular representation is an injective homomorphism into O(|G|) ⊂ O(d-1).
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. "Isomorphic to a subgroup of O(d-1)" is an injective homomorphism into the isometries of R^(d-1). `PT4.Cor.Orb G S` is S/G with the quotient topology. "Θ induces" is the last clause: the class without names of w goes to the orbit of Θ(class of w). The sentence "this is so for d > |G|" is the second clause. -/
theorem thm_B :
    (∀ (d : ℕ), 4 ≤ d → ∀ (G : Type) [Group G] [Finite G], (∃ r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1)), Function.Injective r) →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], Basic S → S.Nonempty → (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb G S), N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w))) ∧
    (∀ (d : ℕ) (G : Type) [Group G] [Finite G], Nat.card G < d → ∃ r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1)), Function.Injective r) := by
  constructor
  · rintro d hd G _ _ ⟨r, hr⟩ ν _ S _ hS hn hb N
    obtain ⟨V, f, v, s, Θ, Θ₀, h1, h2, h3, h4⟩ := PT4.Cor.abstract_group d hd G r hr ν S hS hn hb N
    refine ⟨V, f, v, s, Θ, Θ₀, h1, h2, fun g c => ?_, h4⟩
    obtain ⟨w, rfl⟩ := cl_surj c
    exact h3 g w _ (PT4.Cor.rn_apply (s g) w)
  · intro d G _ _ h
    exact PT4.Cor.small_rep G (by omega)

/-! ## 5. Theorem D and its corollaries -/
/-- a finite group of isometries, its action on S and the clauses (i), (ii) of Theorem D for the polytope v, the isomorphism s, the homeomorphism Θ and the realizations W -/
structure Realizes {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v) : Prop where
  cont : Continuous W
  cls : ∀ y, cl (W y) = Θ.symm y
  equi : ∀ (g : G) (c : Cls v), Θ (s g • c) = g • Θ c
  geo : ∀ g y a, ρ g (pE ((W y).1 a)) = pE ((W (g • y)).1 ((s g : Equiv.Perm V) a))

/--
SOURCE. d ≥ 4, G ⊂ O(d) finite, acting by basic maps on a non-empty basic set S such that no reflection in G fixes a point of S; G acts freely on a finite set J; F_j(y) realizations of polytopes Φ_j of dimension < d, regular in y, Φ_hj = Φ_j, F_hj(hy) = F_j(y). For each N there are a d-polytope P with more than N vertices, an isomorphism s : G → Aut(P), a homeomorphism Θ : M(P) → S, realizations W(y) in the class Θ⁻¹(y), continuous in y, and disjoint lists e_j with (i) Θ(s(g)c) = gΘ(c), (ii) g takes the vertex a of W(y) to the vertex s(g)a of W(gy), (iii) e_hj = s(h)e_j, and in every realization w of P the list e_j is a marked face with the shape F_j(Θ([w])).
HAND PROOF. Reduce to faces Φ_j of dimension d-1 by pyramids. Take a simple invariant polytope X on whose vertices G acts freely (Lemma 3.1) and glue in prisms with the marked facets at vertices of X, moved by G (Lemma 3.2). An element that turns an edge of the special graph is a reflection; it has no fixed point on S by hypothesis. Then cut the special edges with slopes that depend on y and glue hosts into the cells; in each realization each host shows a point y of S, neighbouring hosts show the same point, and the graph is connected. The cuts are chosen so that the only automorphisms are those of G. this file adds the action on the classes and the class of W(y).
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. `noref` is the condition on reflections; `IsMirror r` says that r is the orthogonal reflection in the hyperplane v^⊥ for some v ≠ 0. `Realizes` collects: W continuous, W(y) in the class Θ⁻¹(y), (i) and (ii). Φ_hj = Φ_j is written with the equality of the lists of names (`eI`), of the dimensions (`er`) and of the coordinates (`eφ`), so there are casts. `Reg` is a regular function on S. `FaceAs` is a marked face: the list is injective, its set is a face, and an injective linear map of the homogeneous coordinates takes the vertices of F to positive multiples of the vertices of the face. -/
theorem thm_A (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S]
    (hS : Basic S) (hn : S.Nonempty) (hb : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (noref : ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hr : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → PT4.G.Real (φ j)) (hF : ∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j) (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ Realizes ρ v s Θ W ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ ∀ (w : PT4.G.Real v) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j) := by
  obtain ⟨V, fV, v, s, Θ, e, h1, h2, h3, ⟨W, w1, w2, w3⟩, h5, h6, h7⟩ := PT4.Gf.group_faces hd G ρ hρ ν S hS hn hb noref J free I r φ hr hφ F hF eI er eφ eF N
  refine ⟨V, fV, v, s, Θ, W, e, h1, h2, ⟨w1, fun y => by rw [Homeomorph.eq_symm_apply]; exact w2 y, fun g c => ?_, w3⟩, h5, h6, h7⟩
  obtain ⟨w, rfl⟩ := cl_surj c
  exact h3 g w _ (PT4.Cor.rn_apply (s g) w)

/--
SOURCE. for P and W(y) as in Theorem D an affine map of R^d takes the set of the vertices of W(y) onto itself if and only if it is an element g of G with gy = y.
HAND PROOF. If gy = y, then (ii) of Theorem D says that g takes W(y)_a to W(y)_(s(g)a). Conversely let T take the vertex set onto itself, T(W(y)_a) = W(y)_σ(a). T is onto a set that spans, so it is bijective, σ is an automorphism of the face lattice and σ = s(g) for one g. The renamed realization σW(y) is projectively equivalent to W(y) by T, so by (i) gy = Θ(s(g)[W(y)]) = Θ([W(y)]) = y. Now g and T agree at all vertices of W(y), and these span R^d affinely, so T = g.
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. The hypothesis is `Realizes ρ v s Θ W`, which is what Theorem D gives (the clauses (i), (ii), and W(y) in the class of y). So the statement holds for every polytope and every choice with these clauses; marked faces are allowed, they are not used. S is any space with an action. -/
theorem cor_affine {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v)
    (H : Realizes ρ v s Θ W) (y : S) (T : Ed d →ᵃ[ℝ] Ed d) :
    T '' Set.range (fun a => pE ((W y).1 a)) = Set.range (fun a => pE ((W y).1 a)) ↔ ∃ g : G, g • y = y ∧ ∀ x, T x = ρ g x := by
  classical
  have h5 : ∀ y, Θ (cl (W y)) = y := fun y => by rw [H.cls, Θ.apply_symm_apply]
  have h6 := H.geo
  have h3 : ∀ (g : G) (w w' : PT4.G.Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w) := fun g w w' h => by
    rw [← H.equi, smul_cl]
    exact congrArg (fun u => Θ (cl u)) (Subtype.ext (funext fun a => by
      rw [PT4.Cor.rn_apply', ← h, Equiv.apply_symm_apply]))
  constructor
  · intro hT
    have hw := (W y).2.1
    have inj : Function.Injective (W y).1 := hw.2.injective
    let E : Ed d ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    let T' : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := E.toLinearMap.toAffineMap.comp (T.comp E.symm.toLinearMap.toAffineMap)
    have ex : ∀ a, ∃ b, T (pE ((W y).1 a)) = pE ((W y).1 b) := fun a => by
      have : T (pE ((W y).1 a)) ∈ Set.range (fun a => pE ((W y).1 a)) := by rw [← hT]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨b, hb⟩ := this; exact ⟨b, hb.symm⟩
    choose b hb using ex
    have bs : Function.Surjective b := fun c => by
      have : pE ((W y).1 c) ∈ T '' Set.range (fun a => pE ((W y).1 a)) := by rw [hT]; exact ⟨c, rfl⟩
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := this
      exact ⟨a, inj (E.symm.injective ((hb a).symm.trans ha))⟩
    let σ : Equiv.Perm V := Equiv.ofBijective b ⟨Finite.injective_iff_surjective.2 bs, bs⟩
    have hσ : ∀ a, T' ((W y).1 a) = (W y).1 (σ a) := fun a => congrArg E (hb a)
    have p := PT4.Syd.proj_aff hw T' σ hσ
    have c2 := PT4.Cor.aut_of_proj p
    obtain ⟨w1, e1⟩ := PT4.Cor.renamed c2 (W y)
    have sg : ((s (s.symm ⟨σ, c2⟩)) : Equiv.Perm V) = σ := congrArg Subtype.val (s.apply_symm_apply ⟨σ, c2⟩)
    have fx := h3 (s.symm ⟨σ, c2⟩) (W y) w1 (fun a => by rw [sg]; exact e1 a)
    have q1 : cl w1 = cl (W y) := by
      refine cl_eq.2 ?_
      have := proj_trans (proj_symm (PT4.Cor.proj_renamed e1)) p
      rwa [Equiv.symm_trans_self] at this
    rw [q1, h5] at fx
    refine ⟨s.symm ⟨σ, c2⟩, fx.symm, fun x => ?_⟩
    let R' : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := (E.toLinearMap.comp ((ρ (s.symm ⟨σ, c2⟩)).toLinearEquiv.toLinearMap.comp E.symm.toLinearMap)).toAffineMap
    have q := PT4.Syd.aff_eq (A := T') (B := R') hw.1 (by
      rintro _ ⟨a, rfl⟩
      rw [hσ]
      have : ρ (s.symm ⟨σ, c2⟩) (pE ((W y).1 a)) = pE ((W (s.symm ⟨σ, c2⟩ • y)).1 (((s (s.symm ⟨σ, c2⟩)) : Equiv.Perm V) a)) := h6 (s.symm ⟨σ, c2⟩) y a
      rw [sg, ← fx] at this
      exact (congrArg E this).symm) (E x)
    have q : E (T (E.symm (E x))) = E (ρ (s.symm ⟨σ, c2⟩) (E.symm (E x))) := q
    rw [E.symm_apply_apply] at q
    exact E.injective q
  · rintro ⟨g, gy, hg⟩
    have k : ∀ a, T (pE ((W y).1 a)) = pE ((W y).1 ((s g : Equiv.Perm V) a)) := fun a => by rw [hg, h6, gy]
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (k a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨(s g : Equiv.Perm V).symm a, rfl⟩, by show T (pE _) = pE _; rw [k, Equiv.apply_symm_apply]⟩

/--
SOURCE. d ≥ 4, G ⊂ O(d) finite, k ≥ 1, k even or G without a reflection. For each N there is a d-polytope with more than N vertices, with exactly k classes with names and with Aut(P) isomorphic to G.
HAND PROOF. If G has no reflection, let G act trivially on S = {1, .., k}. If k = 2k', let S = {1, .., k'} × {1, -1} with g(i, ε) = (i, det(g) ε); a reflection has determinant -1 and fixes no point. Both are basic, the maps are polynomial, and Theorem D with J empty applies.
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. The number of classes is `Nat.card (Cls v) = k` with k ≥ 1, so M(P) is finite. "Isomorphic" is `Nonempty (G ≃* combAut v)`. -/
theorem cor_finite (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (k : ℕ) (hk : 1 ≤ k) (h : Even k ∨ ∀ g, ¬ IsMirror (ρ g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Nonempty (G ≃* combAut v) := by
  have q : PT4.Syd.KCl G d N k := by
    rcases h with ⟨j, rfl⟩ | h
    · have := PT4.Syd.cor_even (d := d) hd G ρ hρ (j := j) (by omega) N
      rwa [two_mul] at this
    · exact PT4.Syd.cor_k hd G ρ hρ h hk N
  obtain ⟨V, f, v, e, a, b, c⟩ := q
  exact ⟨V, f, v, a, b, c, ⟨e⟩⟩

/--
SOURCE. d ≥ 4, ρ in O(d), ρ² = 1 ≠ ρ, A and B two realizations with rational coordinates of a polytope of dimension < d. For each N there is a d-polytope P with more than N vertices, exactly two automorphisms 1 and s, exactly two classes with names, disjoint lists e and s(e), with the shapes A, B in one class and B, A in the other, and realizations w, w' in the two classes with ρ(w_a) = w'_s(a).
HAND PROOF. G = {1, ρ} acts on S = J = {1, -1} by the sign. So ρ has no fixed point on S, and G acts freely on J. Put F_j(y) = A if jy = 1 and B if jy = -1; the coordinates are polynomials of degree ≤ 1 with rational coefficients, and F_(-j)(-y) = F_j(y). Theorem D gives P; e = e_1, s(e) = e_(-1), w = W(1), w' = W(-1).
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. A and B are elements of `Real g` for a polytope g of dimension k < d, with rational coordinates. The list s(e) is e2, with e2 i = s (e1 i). The two classes are c1 ≠ c2, and each class is one of them. -/
theorem cor_exchange (d : ℕ) (hd : 4 ≤ d) (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) (r1 : r ≠ 1) (I : Type) [Finite I] (k : ℕ) (hk : k < d) (g : I → Fin k → ℝ) (hg : IsPolytope g) (A B : PT4.G.Real g)
    (hA : ∀ i a, ∃ q : ℚ, A.1 i a = q) (hB : ∀ i a, ∃ q : ℚ, B.1 i a = q) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e1 e2 : I → V) (c1 c2 : Cls v) (W1 W2 : PT4.G.Real v), N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
      c1 ≠ c2 ∧ (∀ c : Cls v, c = c1 ∨ c = c2) ∧ (∀ i, e2 i = s (e1 i)) ∧ Disjoint (Set.range e1) (Set.range e2) ∧
      (∀ w : PT4.G.Real v, cl w = c1 → FaceAs A.1 w.1 e1 ∧ FaceAs B.1 w.1 e2) ∧ (∀ w : PT4.G.Real v, cl w = c2 → FaceAs B.1 w.1 e1 ∧ FaceAs A.1 w.1 e2) ∧
      cl W1 = c1 ∧ cl W2 = c2 ∧ ∀ a, r (pE (W1.1 a)) = pE (W2.1 (s a)) :=
  PT4.Gf.exchange hd r rr r1 hk hg A B hA hB N

/-! ## 6. Theorem E -/
/-- an affine map T ≠ 1 with T T = 1 that fixes each point of a hyperplane -/
def IsAffineReflection {d : ℕ} (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Prop :=
  T ≠ AffineMap.id ℝ _ ∧ (∀ x, T (T x) = x) ∧ ∃ (b : ℝ) (a : Fin d → ℝ), a ≠ 0 ∧ ∀ x, b + ∑ k, a k * x k = 0 → T x = x

theorem affRefl_of {d : ℕ} {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} (h : IsAffineReflection T) : PT4.MrcE.AffRefl T := by
  obtain ⟨h1, h2, b, a, ha, h3⟩ := h
  -- a point x0 of the hyperplane and a direction u with a.u = 1
  have aa : (∑ k, a k * a k) ≠ 0 := by
    intro h; apply ha; funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (a k)).1 h i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this
  let u : Fin d → ℝ := (∑ k, a k * a k)⁻¹ • a
  have au : ∑ k, a k * u k = 1 := by
    show ∑ k, a k * ((∑ k, a k * a k)⁻¹ * a k) = 1
    rw [← inv_mul_cancel₀ aa, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  let l : (Fin d → ℝ) → ℝ := fun x => b + ∑ k, a k * x k
  have ls : ∀ x (c : ℝ) (y), l (x + c • y) = l x + c * ∑ k, a k * y k := fun x c y => by
    show b + ∑ k, a k * (x k + c * y k) = b + ∑ k, a k * x k + c * ∑ k, a k * y k
    rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have Tl : ∀ x y, T (x + y) = T x + T.linear y := fun x y => by
    have := T.map_vadd x y; simp only [vadd_eq_add] at this; rw [add_comm x y, this, add_comm]
  -- T x = x - 2 l(x) n
  let n : Fin d → ℝ := (1 / 2 : ℝ) • (u - T.linear u)
  have form : ∀ x, T x = x - (2 * l x) • n := fun x => by
    have hx : l (x + (-l x) • u) = 0 := by rw [ls, au]; ring
    have e1 := h3 _ hx
    have e2 := Tl (x + (-l x) • u) (l x • u)
    rw [e1] at e2
    have e3 : x + (-l x) • u + l x • u = x := by module
    rw [e3, map_smul] at e2
    rw [e2]; show _ = x - (2 * l x) • ((1 / 2 : ℝ) • (u - T.linear u)); module
  -- a.n = 1 since T is an involution and not 1
  have n0 : n ≠ 0 := fun h => h1 (AffineMap.ext fun x => by rw [form, h, smul_zero, sub_zero]; rfl)
  refine ⟨b, a, n, ?_, form⟩
  have hu := h2 (u + (-l u + 1) • u)
  have lx : l (u + (-l u + 1) • u) = 1 := by rw [ls, au]; ring
  rw [form (T _), form (u + _), lx] at hu
  have lt : l (u + (-l u + 1) • u - (2 * 1 : ℝ) • n) = 1 - 2 * ∑ k, a k * n k := by
    rw [sub_eq_add_neg, ← neg_smul, ls, lx]; ring
  rw [lt] at hu
  have e : (4 * (1 - ∑ k, a k * n k)) • n = 0 := by
    have := sub_eq_zero.2 hu
    rw [← neg_eq_zero, ← this]; module
  have := (smul_eq_zero.1 e).resolve_right n0
  linarith

/--
SOURCE. P a d-polytope, d ≥ 1, T an affine reflection that takes the vertex set of a realization w onto itself, s the automorphism with T(w_a) = w_s(a). If the component of [w] in M(P) is compact, then (i) P has a facet A with s(A) ≠ A such that each vertex is in A or s(A), or (ii) P has a vertex a with s(a) ≠ a such that each facet contains a or s(a).
HAND PROOF. Take T(x,t) = (x,-t). Stretch the vertices with t < 0 by a factor λ > 0; with the forms f(x, t/λ) for the facets on that side this is again a realization w^λ, and [w^λ] is in the component of [w]. Each cyclic product of quotients f_B(ŵ_a)/f_B(ŵ_a') is a continuous positive function on M(P), so it is bounded away from 0 and infinity on a compact set. Let A be a facet on the side t ≥ 0. If a vertex u with t > 0 is not on A, the product for u, s(u), A, s(A) tends to 0. So all vertices with t > 0 are on A. If there are two such vertices and a vertex with t = 0 is not on A, a second product is equal to λ. So all vertices with t ≥ 0 are on A: this is (i). If there is only one vertex a with t > 0, each facet contains a or s(a), since no facet lies in t = 0: this is (ii).
FIDELITY. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. T ≠ 1, T² = 1, and T fixes each point of a hyperplane b + a·x = 0, a ≠ 0. The automorphism s is given by "there is exactly one s with T(w_a) = w_s(a)", it lies in Aut(P), and the claim is stated for it. The component is `connectedComponent (cl w)` in `Cls v`. `PT4Fin.IsFacet` is a maximal proper face. d ≥ 1 is not assumed; it follows, since a hyperplane with a ≠ 0 exists. -/
theorem thm_E (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : PT4.G.Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (IsCompact (connectedComponent (cl w)) →
      (∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) := by
  have := Fintype.ofFinite V
  have inj : Function.Injective w.1 := w.2.1.2.injective
  have ex : ∀ i, ∃ j, T (w.1 i) = w.1 j := fun a => by
    have : T (w.1 a) ∈ Set.range w.1 := by rw [← hs]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := this; exact ⟨b, hb.symm⟩
  choose b hb using ex
  have bi : Function.Injective b := fun i j h => by
    have := congrArg T ((hb i).trans ((congrArg w.1 h).trans (hb j).symm))
    rw [hT.2.1, hT.2.1] at this; exact inj this
  let σ : Equiv.Perm V := Equiv.ofBijective b ⟨bi, Finite.surjective_of_injective bi⟩
  refine ⟨σ, ⟨hb, PT4.Cor.aut_of_proj (PT4.Syd.proj_aff w.2.1 T σ hb), fun hK => ?_⟩, fun τ hτ => Equiv.ext fun a => inj ((hτ.1 a).symm.trans (hb a))⟩
  obtain ⟨s, -, s2, s3⟩ := PT4.MrcE.compact_forces d V v hv w T (affRefl_of hT) (fun i => ⟨b i, hb i⟩) hK
  have : s = σ := Equiv.ext fun a => inj ((s2 a).trans (hb a))
  subst this; exact s3

end PL.N1

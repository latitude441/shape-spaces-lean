/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Fields.Core
public import NamelessShapes.RegularMapsWithoutNames
public import NamelessShapes.ProjectiveStabilizer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
marks_step. The proof is that of `group_faces` (Library/GroupWithMarkedFaces/Main.lean) with `core_fields` in the place of `core`. Pyramids raise each dimension r_j to d - 1 and keep the coordinates regular. The action on J is free, so each j is h i for exactly one h and one representative i of its orbit, and the list of j is the list e(h,i) of `core_fields`. Theta is regular in both directions because the coordinates of Theta(class of w) are regular in w and the realizations W(y) have regular coordinates.
fields_with_marks. As in `theorem_D_names`: add to the marked faces two copies of G with the block of dimension d - 1 at each place. By `two_blocks` a linear map that has all vectors (1, w_a) as eigenvectors is a multiple of the identity.
fields_with_group. This is `fields_with_marks` without marked faces.

=== STATEMENTS
All words are those of `Challenge.lean`; IsRegularBothWays is the word of `RegularMapsWithoutNames.lean`, NamesDetermine that of `ProjectiveStabilizer.lean` (clause (iv) of Theorem D), FixesHyperplane that of `HyperplaneElements.lean`.
* fields_with_marks : Let d >= 4, let kappa be a real number, let a finite group G act on R^d faithfully by linear maps whose matrices have entries in Q(kappa), and let G act by regular maps on a non-empty basic set S on which the constant kappa is regular, such that no element of G that fixes a hyperplane fixes a point of S. Let G act on a finite set J such that only 1 fixes an element of J, and for j in J let F_j(y), y in S, be realizations with regular coordinates of a polytope Phi_j of a dimension less than d, where the list of names and the dimension of Phi_(hj) are those of Phi_j and F_(hj)(hy) = F_j(y). Then for each N there are a d-polytope v with more than N vertices, an isomorphism s from G to Aut(v), a homeomorphism Theta from the shape space with names to S that is regular in both directions, realizations W(y) in the classes of y with regular coordinates and pairwise disjoint lists e_j such that: the linear map g takes the vertex a of W(y) to the vertex s(g)a of W(gy); Theta(s(g)c) = g Theta(c); e_(hj) = s(h) e_j; in each realization w the list e_j is a marked face with the shape F_j(Theta(class of w)); and the names determine the projective maps.
* fields_with_group : The same without marked faces and without the last clause.
The hypothesis "kappa is algebraic" of Theorem 4.3 is not needed here: it is not used. The number kappa is regular on a non-empty basic set, and this already makes it algebraic; that fact is not proved here. The equation Phi_(hj) = Phi_j of Theorem D is not used either, so it is not a hypothesis.
Reader verdict: `fields_with_group` STRONGER than the case of Theorem 4.3 (c) without marked faces.
-/

/-! # Fields of realization with a group: the theorem for a set on which the constants are regular -/

open Module Set

namespace NamelessShapes.Fields

open NamelessShapes.Challenge NamelessShapes.RegularMaps NamelessShapes.Reflections PT4.G

set_option maxHeartbeats 1000000 in
/-- The theorem with marked faces before the clause on the names is added: all clauses of `fields_with_marks` but the last. Hand proof: that of `group_faces` with `core_fields` in the place of `core`; the details are at the top of the file. -/
theorem marks_step {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty)
    (hG : ∀ (g : G) k, Challenge.IsRegular fun y : S => (g • y : S).1 k)
    (hκS : Challenge.IsRegular fun _ : S => κ) (hr : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hrd : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsRegularBothWays Θ ∧
      ((∀ y, Θ (cls (W y)) = y) ∧ (∀ a k, Challenge.IsRegular fun y => (W y).1 a k) ∧ (∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
        ∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 + 1 := ⟨d - 4, by omega⟩
  let J0 : Type := Quotient (MulAction.orbitRel G J)
  let mk : J → J0 := Quotient.mk (MulAction.orbitRel G J)
  have mk_s : ∀ (h : G) j, mk (h • j) = mk j := fun h j => Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, rfl⟩)
  have ex : ∀ j, ∃ h : G, h • (mk j).out = j := fun j => by
    have h1 : (MulAction.orbitRel G J) (mk j).out j := Quotient.exact (Quotient.out_eq (mk j))
    obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.1 h1
    exact ⟨h⁻¹, by rw [← hh]; exact inv_smul_smul h j⟩
  choose hh hhj using ex
  have frr : ∀ (a b : G) (j : J), a • j = b • j → a = b := fun a b j h => by
    have : b⁻¹ * a = 1 := free _ j (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  have hhm : ∀ (h : G) j, hh (h • j) = h * hh j := fun h j => by
    refine frr _ _ (mk j).out ?_
    rw [mul_smul, hhj j]
    have := hhj (h • j); rwa [mk_s] at this
  have qI : ∀ j, I j = I (mk j).out := fun j => (congrArg I (hhj j)).symm.trans (eI _ _)
  choose I' fI g' F' b a1 a2 a3 using fun i : J0 => PT4.Dma.pyr_to (D := k + 3) (Nat.lt_succ_iff.1 (hrd i.out)) (hφ i.out) (F i.out) (hF i.out)
  obtain ⟨V, fV, v, s, Θ, W, e, c1, c2, c3, ⟨c4, c4a, c4r, c4t⟩, c5, c6, c7⟩ := PT4.Gf.core_fields (D := k + 3) (by omega) (PT4.Fdm.W.Sy.famHostW k) A hA hK S hS hn hG hκS hr F' a2 N
  let E : G → ∀ i : J0, I i.out → V := fun g i x => e g i (b i x)
  have Ec : ∀ (g : G) (i i' : J0) (_ : i = i') (A : Type) (p1 : A = I i.out) (p2 : A = I i'.out) (x : A), E g i (cast p1 x) = E g i' (cast p2 x) := by rintro g i _ rfl A p1 p2 x; rfl
  refine ⟨V, fV, v, s, Θ, W, fun j x => E (hh j) (mk j) (cast (qI j) x), c1, c2, ⟨c4t, W, fun y => Θ.injective ((c4 y).trans (Θ.apply_symm_apply y).symm), c4r⟩, ⟨c4, c4r, c4a, c3⟩, fun j j' ne => ?_, fun h j x => ?_, fun w j => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', h⟩
    obtain ⟨h1, h2⟩ := c6 _ _ _ _ _ _ h
    exact ne (by rw [← hhj j, ← hhj j', h1, h2])
  · show E (hh (h • j)) (mk (h • j)) (cast _ x) = _
    rw [hhm, Ec _ _ _ (mk_s h j) _ _ ((eI h j).trans (qI j)) x]
    show e (h * hh j) (mk j) (b _ (cast _ x)) = (s h : Equiv.Perm V) (e (hh j) (mk j) (b _ (cast _ (cast _ x))))
    rw [c5, cast_cast]
  · have h1 : PT4.G.FaceAs (F (mk j).out ((hh j)⁻¹ • Θ (PT4.G.cl w))).1 w.1 (E (hh j) (mk j)) := PT4.Fd.FaceAs.trans (ε := b (mk j)) (e := e (hh j) (mk j)) (a3 _ _) (c7 w _ _)
    have key : ∀ (h : G) (i j : J) (q : h • i = j) (y : S) (p : I j = I i) (E : I i → V), PT4.G.FaceAs (F i (h⁻¹ • y)).1 w.1 E → PT4.G.FaceAs (F j y).1 w.1 fun x => E (cast p x) := by
      rintro h i _ rfl y p E H
      exact PT4.Gf.faceAs_cast p (er h i) (fun x a => by have := eF h i (h⁻¹ • y) x a; rwa [smul_inv_smul] at this) H
    exact key _ _ _ (hhj j) _ _ _ h1

/-- **Theorem D with fields, for a set on which the constants are regular.** Let `d ≥ 4`, let the finite group `G` act faithfully on `ℝ^d` by matrices with entries in `ℚ(κ)`, and by regular maps on a non-empty basic set `S` on which the constant `κ` is a regular function. Suppose that no element of `G` that fixes each point of a hyperplane fixes a point of `S`. Let `F_j`, `j ∈ J`, be marked faces as in Theorem D, with coordinates that are regular on `S`. Then for each `N` there are `P`, `s`, `Θ`, `W`, `e_j` as in Theorem D, where the matrices of `G` take the vertices of `W(y)` to those of `W(gy)`, and `Θ` is regular in both directions.
Hand proof: add two copies of `G` with a block to the marked faces of `marks_step`; two disjoint faces that are blocks make each projective map with all names fixed the identity (`two_blocks`). -/
theorem fields_with_marks {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty)
    (hG : ∀ (g : G) k, Challenge.IsRegular fun y : S => (g • y : S).1 k)
    (hκS : Challenge.IsRegular fun _ : S => κ) (hr : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hrd : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsRegularBothWays Θ ∧
      ((∀ y, Θ (cls (W y)) = y) ∧ (∀ a k, Challenge.IsRegular fun y => (W y).1 a k) ∧ (∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
        ∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ NamesDetermine v := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  have ht : 2 ≤ t := by omega
  have B := block_polytope ht
  let J' : Type := J ⊕ (G × Bool)
  let _ : MulAction G J' :=
    { smul := fun h => Sum.map (fun j => h • j) fun p => (h * p.1, p.2)
      one_smul := by rintro (j | ⟨p, b⟩); exacts [congrArg Sum.inl (one_smul G j), congrArg (fun q => Sum.inr (q, b)) (one_mul p)]
      mul_smul := by rintro g h (j | ⟨p, b⟩); exacts [congrArg Sum.inl (mul_smul g h j), congrArg (fun q => Sum.inr (q, b)) (mul_assoc g h p)] }
  let I' : J' → Type := Sum.elim I fun _ => BN t
  let r' : J' → ℕ := Sum.elim r fun _ => t
  let φ' : ∀ j, I' j → Fin (r' j) → ℝ := fun j => match j with
    | .inl j => φ j
    | .inr _ => block t
  let F' : ∀ j, S → Realization (φ' j) := fun j => match j with
    | .inl j => F j
    | .inr _ => fun _ => ⟨block t, B, fun Z => by simp [Equiv.coe_refl, Set.image_id, φ']⟩
  have : ∀ j, Finite (I' j) := by rintro (j | p); exacts [inferInstanceAs (Finite (I j)), inferInstanceAs (Finite (BN t))]
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h3', h4, h5, h6⟩ := marks_step hd G κ A hA hK ν S hS hn hG hκS hr J'
    (by rintro h (j | ⟨p, b⟩) q
        · exact free h j (Sum.inl_injective q)
        · exact mul_eq_right.1 (congrArg Prod.fst (Sum.inr_injective q)))
    I' r' φ' (by rintro (j | p); exacts [hrd j, Nat.lt_succ_self t]) (by rintro (j | p); exacts [hφ j, B]) F'
    (by rintro (j | p) i a
        · exact hF j i a
        · obtain ⟨c, hc⟩ := block_rational t i a
          refine ⟨MvPolynomial.C c, 1, fun y => ⟨by simp, ?_⟩⟩
          show block t i a = _
          rw [hc]; simp)
    (by rintro h (j | p); exacts [eI h j, rfl]) (by rintro h (j | p); exacts [er h j, rfl])
    (by rintro h (j | p) y i a; exacts [eF h j y i a, rfl]) N
  refine ⟨V, fV, v, s, Θ, W, fun j => e (.inl j), h1, h2, h3, h3', fun i j q => h4 _ _ fun q' => q (Sum.inl_injective q'), fun h j i => h5 h (.inl j) i, fun w j => h6 w (.inl j), fun w g k hg => ?_⟩
  exact two_blocks ht (h6 w (.inr (1, true))) (h6 w (.inr (1, false))) (h4 _ _ fun q => Bool.noConfusion (congrArg Prod.snd (Sum.inr_injective q))) g k hg

/-- **Fields of realization with a group.** Let `d ≥ 4`, let the finite group `G` act faithfully on `ℝ^d` by matrices with entries in `ℚ(κ)`, and by regular maps on a non-empty basic set `S` on which the constant `κ` is a regular function. Suppose that no element of `G` that fixes each point of a hyperplane fixes a point of `S`. For each `N` there are a `d`-polytope `v` with more than `N` vertices, an isomorphism `s` from `G` to its group of automorphisms, a homeomorphism `Θ` from its shape space with names to `S` that is regular in both directions, and realizations `W(y)` in the class of `y` with coordinates that are regular on `S`, such that the matrix of `g` takes the vertex `a` of `W(y)` to the vertex `s(g)a` of `W(gy)`, and `Θ(s(g)c) = g Θ(c)`.
Hand proof: `fields_with_marks` with no marked face. -/
theorem fields_with_group (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty)
    (hG : ∀ (g : G) k, Challenge.IsRegular fun y : S => (g • y : S).1 k)
    (hκS : Challenge.IsRegular fun _ : S => κ) (hr : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ IsRegularBothWays Θ ∧ (∀ y, Θ (cls (W y)) = y) ∧ (∀ a k, Challenge.IsRegular fun y => (W y).1 a k) ∧
      (∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
      ∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w) := by
  let _ : MulAction G Empty := { smul := fun _ j => j, one_smul := fun j => j.elim, mul_smul := fun _ _ j => j.elim }
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, ⟨h4, h5, h6, h7⟩, -⟩ := fields_with_marks hd G κ A hA hK ν S hS hn hG hκS hr Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  exact ⟨V, fV, v, s, Θ, W, h1, h2, h3, h4, h5, h6, h7⟩

end NamelessShapes.Fields

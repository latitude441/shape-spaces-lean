/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.OddStabilizers
public import NamelessShapes.DiagonalLemma
public import NamelessShapes.SymmetryLociAll
public import NamelessShapes.SmallClaims
public import NamelessShapes.ExampleInterval

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Shape spaces with names and basic sets; stars with an odd number of legs; actions with odd stabilizers

HAND PROOF. (`shape_spaces_are_basic_sets`) `G2_all` without marked faces gives a non-empty basic set and a homeomorphism from the shape space with names to it. Conversely Theorem C for the group with one element gives a polytope for each non-empty basic set.
(`odd_star_symmetry`) Let p be the centre of an open star with an odd number m of legs in the space without names. Suppose that all classes with names over p have a stabilizer of odd order. By `odd_part_shape` the point p has an open neighbourhood O that is homeomorphic to a basic set R. The points of the star with a parameter less than ε form an open star with m legs, and for a small ε they lie in O (`small_star`).
R is homeomorphic to a shape space with names, so this space has an open subset that is homeomorphic to the star with m legs. This contradicts Theorem B (i). So a class c over p has a stabilizer of even order. It contains an element s of order two (theorem of Cauchy). The diagonal lemma for the group {1, s} gives a realization in c on which s acts by a change of signs of the coordinates.
(`end_point_is_centre`) The star with one leg is [0,1), and it is open in [0,1].
(`odd_actions`) By `odd_part_basic` the orbits of the points with odd stabilizers form a space that is homeomorphic to a basic set. Here these are all orbits. Then use `shape_spaces_are_basic_sets`. If the action is free, all stabilizers have order 1. If the group has odd order, all stabilizers have odd order.

STATEMENTS.
* `shape_spaces_are_basic_sets` : (1) for each polytope of any dimension the shape space with names is homeomorphic to a non-empty basic set; (2) for each non-empty basic set S, each d ≥ 4 and each N there is a d-polytope with more than N vertices whose shape space with names is homeomorphic to S.
* `spaces_with_names` : a topological space is homeomorphic to the shape space with names of some polytope if and only if it is homeomorphic to a non-empty basic set.
* `odd_star_symmetry` : if a point p of the space without names has an open neighbourhood that is a star with an odd number of legs and with centre p, then p is the class of a realization w with a projective symmetry of order two; it acts on w by a change of signs of the coordinates.
* `end_point_is_centre` : an end point of [0,1] is such a centre, with one leg.
* `odd_actions` : an action by basic maps that is free, or of a group of odd order, or only with stabilizers of odd order, has an orbit space that is homeomorphic to a basic set and, if it is not empty, to the shape space with names of a d-polytope with more than N vertices, for each d ≥ 4 and each N.
* `odd_shapes` : the same for the action of the automorphism group of a polytope on its shape space, so for the space without names.

FIDELITY. All spaces are those of `Challenge.lean`. "Star with m legs" is `Star m`; its centre is the common point with the parameter 0 of the legs. A projective symmetry of order two is an automorphism s ≠ 1 with s s = 1 that is induced by a projective map of w to itself; here this map is x ↦ (± x_1, ..., ± x_d), and not all signs are +.
The converse of `odd_star_symmetry` is not claimed. No published theorem is a hypothesis.
Reader verdict (an AI reader who compared the Lean statement with the printed sentences and did not see the proof; `CORRESPONDENCE.md` has the entry, `Readings/README.md` the list): `shape_spaces_are_basic_sets`, `spaces_with_names` FAITHFUL. `odd_star_symmetry` FAITHFUL. `end_point_is_centre` FAITHFUL; it is about the space [0,1], not about a polytope. `odd_actions`, `odd_shapes` FAITHFUL ON A SMALLER SCOPE: finite groups, and all of the printed sentence but its words "in general of another polytope".
-/

open Set Topology MvPolynomial

namespace NamelessShapes.PrintedSentences

open NamelessShapes.Challenge NamelessShapes.Solution

/-! ## Basic sets -/

/-- The shape space with names of a polytope is homeomorphic to a non-empty basic set.
HAND PROOF. This is `G2_all` without marked faces. -/
theorem named_is_basic {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)), IsBasic S ∧ S.Nonempty ∧ Nonempty (ShapeSpace v ≃ₜ S) := by
  obtain ⟨ν, S, G, Θ, hI, -, ⟨c1, c2⟩, -⟩ := PT4.G.G2_all d V v hv Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  exact ⟨ν, hI.finν, S, hI.basic, ⟨_, (Θ (PT4.G.cl ⟨v, hv, fun Z => by simp⟩)).2⟩, ⟨⟨Θ, c1, c2⟩⟩⟩

/-- Each non-empty basic set is the shape space with names of a d-polytope with more than N vertices, for each d ≥ 4.
HAND PROOF. This is Theorem C for the group with one element. -/
theorem basic_is_named {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (hn : S.Nonempty) (d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ S) := by
  let _ : MulAction Unit S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hb : ActsByBasicMaps Unit S := Remarks.ActsByPolynomials.basic hS fun _ => ⟨fun i => X i, fun y i => (aeval_X _ i).symm⟩
  obtain ⟨V, fV, v, -, Θ, -, h1, h2, -, -⟩ := theorem_C.1 d hd Unit (theorem_C.2 d Unit (by rw [Nat.card_unique]; omega)) ν S hS hn hb N
  exact ⟨V, fV, v, h1, h2, ⟨Θ⟩⟩

/-- **The sentence of the abstract on labels.** (1) For each polytope of any dimension the shape space with names is homeomorphic to a non-empty basic set. (2) Each non-empty basic set is homeomorphic to the shape space with names of a d-polytope with more than N vertices, for each d ≥ 4 and each N.
HAND PROOF. `named_is_basic` and `basic_is_named`. -/
theorem shape_spaces_are_basic_sets :
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v →
      ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)), IsBasic S ∧ S.Nonempty ∧ Nonempty (ShapeSpace v ≃ₜ S)) ∧
    ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ S) :=
  ⟨fun _ _ _ _ hv => named_is_basic hv, fun _ _ _ hS hn d hd N => basic_is_named hS hn d hd N⟩

/-- **The same with "exactly".** A topological space is homeomorphic to the shape space with names of some polytope if and only if it is homeomorphic to a non-empty basic set.
HAND PROOF. `shape_spaces_are_basic_sets` with d = 4. -/
theorem spaces_with_names (X : Type) [TopologicalSpace X] :
    (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ ShapeSpace v)) ↔
      ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)), IsBasic S ∧ S.Nonempty ∧ Nonempty (X ≃ₜ S) := by
  constructor
  · rintro ⟨d, V, fV, v, hv, ⟨H⟩⟩
    obtain ⟨ν, fν, S, h1, h2, ⟨K⟩⟩ := named_is_basic hv
    exact ⟨ν, fν, S, h1, h2, ⟨H.trans K⟩⟩
  · rintro ⟨ν, fν, S, h1, h2, ⟨K⟩⟩
    obtain ⟨V, fV, v, -, hv, ⟨H⟩⟩ := basic_is_named h1 h2 4 le_rfl 0
    exact ⟨4, V, fV, v, hv, ⟨K.trans H.symm⟩⟩

/-! ## Stars -/

/-- The parameter of a point of a star: its distance from the centre. -/
def par {m : ℕ} : Star m → ℝ := Quot.lift (fun p => (p.2 : ℝ)) (by rintro p q (rfl | ⟨h, h'⟩); exacts [rfl, h.trans h'.symm])

theorem par_continuous {m : ℕ} : Continuous (par (m := m)) := continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd)

/-- Two points of the legs give the same point of the star if and only if they are equal or both have the parameter 0. -/
theorem star_eq {m : ℕ} (p q : Fin m × Ico (0 : ℝ) 1) : (Quot.mk _ p : Star m) = Quot.mk _ q ↔ p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have E : Equivalence fun p q : Fin m × Ico (0 : ℝ) 1 => p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
    refine ⟨fun _ => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩, ?_⟩
    rintro x y z (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1, h'.2⟩
  exact E.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- Each open set that contains the centre of a star contains a smaller open star, given by all points with a parameter less than some ε.
HAND PROOF. On each of the finitely many legs the open set contains an interval [0,ε_k). Let ε be the least of these numbers. The map t ↦ ε t of the legs is a homeomorphism of the star to the smaller star. -/
theorem small_star {m : ℕ} (G : Set (Star m)) (hG : IsOpen G) (k0 : Fin m) (h0 : (Quot.mk _ (k0, ⟨0, le_rfl, one_pos⟩) : Star m) ∈ G) :
    ∃ B : Set (Star m), IsOpen B ∧ B ⊆ G ∧ Nonempty (B ≃ₜ Star m) := by
  have cen : ∀ k : Fin m, (Quot.mk _ (k, ⟨0, le_rfl, one_pos⟩) : Star m) ∈ G := fun k => by
    have : (Quot.mk _ (k, ⟨0, le_rfl, one_pos⟩) : Star m) = Quot.mk _ (k0, ⟨0, le_rfl, one_pos⟩) := Quot.sound (Or.inr ⟨rfl, rfl⟩)
    rw [this]; exact h0
  have ex : ∀ k : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ t : Ico (0 : ℝ) 1, (t : ℝ) < ε → (Quot.mk _ (k, t) : Star m) ∈ G := fun k => by
    have o : IsOpen {t : Ico (0 : ℝ) 1 | (Quot.mk _ (k, t) : Star m) ∈ G} := hG.preimage (continuous_quot_mk.comp (Continuous.prodMk_right k))
    obtain ⟨ε, e1, e2⟩ := Metric.isOpen_iff.1 o ⟨0, le_rfl, one_pos⟩ (cen k)
    refine ⟨ε, e1, fun t ht => e2 ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]; exact ht
  choose e he1 he2 using ex
  have : Nonempty (Fin m) := ⟨k0⟩
  obtain ⟨k1, hk1⟩ := Finite.exists_min e
  let ε : ℝ := min (e k1) 1
  have ε0 : 0 < ε := lt_min (he1 k1) one_pos
  have ε1 : ε ≤ 1 := min_le_right _ _
  let B : Set (Star m) := {x | par x < ε}
  have oB : IsOpen B := isOpen_lt par_continuous continuous_const
  let sc : Star m → B := Quot.lift (fun p => ⟨Quot.mk _ (p.1, ⟨ε * p.2, mul_nonneg ε0.le p.2.2.1, (mul_lt_of_lt_one_right ε0 p.2.2.2).trans_le ε1⟩), show ε * (p.2 : ℝ) < ε from mul_lt_of_lt_one_right ε0 p.2.2.2⟩) (by
    rintro p q (rfl | ⟨h, h'⟩)
    · rfl
    · exact Subtype.ext (Quot.sound (Or.inr ⟨by show ε * (p.2 : ℝ) = 0; rw [h, mul_zero], by show ε * (q.2 : ℝ) = 0; rw [h', mul_zero]⟩)))
  let q : Fin m × Ico (0 : ℝ) 1 → Star m := Quot.mk _
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hqB : IsQuotientMap (B.restrictPreimage q) := hq.restrictPreimage_isOpen oB
  have lt1 : ∀ p : q ⁻¹' B, ε⁻¹ * (p.1.2 : ℝ) < 1 := fun p => by
    have : (p.1.2 : ℝ) < ε := p.2
    rw [inv_mul_lt_iff₀ ε0, mul_one]; exact this
  let un : q ⁻¹' B → Star m := fun p => Quot.mk _ (p.1.1, ⟨ε⁻¹ * p.1.2, mul_nonneg (inv_nonneg.2 ε0.le) p.1.2.2.1, lt1 p⟩)
  have cun : Continuous un := continuous_quot_mk.comp (by fun_prop)
  have csc : Continuous sc := continuous_quot_lift _ (by
    refine Continuous.subtype_mk (continuous_quot_mk.comp ?_) _
    fun_prop)
  have su : ∀ p, sc (un p) = B.restrictPreimage q p := fun p => by
    refine Subtype.ext (congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext ?_)))
    show ε * (ε⁻¹ * (p.1.2 : ℝ)) = p.1.2
    rw [← mul_assoc, mul_inv_cancel₀ ε0.ne', one_mul]
  have inj : Function.Injective sc := by
    rintro ⟨p⟩ ⟨r⟩ h
    have h1 : (Quot.mk _ (p.1, ⟨ε * p.2, _⟩) : Star m) = Quot.mk _ (r.1, ⟨ε * r.2, _⟩) := congrArg Subtype.val h
    have h2 : (p.2 : ℝ) = r.2 := by
      have := congrArg par h1
      exact mul_left_cancel₀ ε0.ne' this
    by_cases h3 : (p.2 : ℝ) = 0
    · exact Quot.sound (Or.inr ⟨h3, h2 ▸ h3⟩)
    · have h4 := (star_eq _ _).1 h1
      rcases h4 with h4 | ⟨h4, -⟩
      · have : p.1 = r.1 := (Prod.mk.inj h4).1
        exact congrArg (Quot.mk _) (Prod.ext this (Subtype.ext h2))
      · exact absurd h4 (mul_ne_zero ε0.ne' h3)
  have sur : Function.Surjective sc := fun b => by
    obtain ⟨p, rfl⟩ := hqB.surjective b
    exact ⟨un p, su p⟩
  let E : Star m ≃ B := Equiv.ofBijective sc ⟨inj, sur⟩
  have cinv : Continuous E.symm := by
    refine hqB.continuous_iff.2 ?_
    have : E.symm ∘ B.restrictPreimage q = un := funext fun p => by
      show E.symm (B.restrictPreimage q p) = un p
      rw [Equiv.symm_apply_eq]; exact (su p).symm
    rw [this]; exact cun
  refine ⟨B, oB, ?_, ⟨(Homeomorph.mk E csc cinv).symm⟩⟩
  rintro ⟨p⟩ hp
  have hp : (p.2 : ℝ) < ε := hp
  exact he2 p.1 p.2 (hp.trans_le ((min_le_left _ _).trans (hk1 p.1)))

/-- **The sentence after Corollary 6.7.** Let a point p of the space without names have an open neighbourhood U that is a star with an odd number of legs and with its centre at p. Then p is the class of a realization w with a projective symmetry s of order two; s acts on w by a change of signs of the coordinates.
HAND PROOF. See the head of the file. -/
theorem odd_star_symmetry {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {m : ℕ} (hm : Odd m) (p : ShapeSpace₀ v) (U : Set (ShapeSpace₀ v)) (hU : IsOpen U) (hp : p ∈ U)
    (H : U ≃ₜ Star m) (hc : ∃ k, H ⟨p, hp⟩ = Quot.mk _ (k, ⟨0, le_rfl, one_pos⟩)) :
    ∃ (w : Realization v) (s : Equiv.Perm V), cls₀ w = p ∧ s ∈ Aut v ∧ s ≠ 1 ∧ s * s = 1 ∧ IsProjIso w.1 w.1 s ∧
      ∃ χ : Fin d → ℤˣ, χ ≠ 1 ∧ ∀ a i, w.1 (s a) i = ((χ i : ℤ) : ℝ) * w.1 a i := by
  classical
  obtain ⟨oO, κ, fκ, R, hR, ⟨h⟩⟩ := Reflections.odd_part_shape (v := v) hv
  let O : Set (ShapeSpace₀ v) := {c | ∀ w, PT4.G.cl0 w = c → Odd (Nat.card (MulAction.stabilizer (PT4.Grp.combAut v) (PT4.G.cl w)))}
  have oO : IsOpen O := oO
  let h : O ≃ₜ R := h
  -- the point p is not in the odd part
  have np : p ∉ O := fun hpO => by
    obtain ⟨k, hk⟩ := hc
    let G : Set (Star m) := {x | (H.symm x).1 ∈ O}
    have oG : IsOpen G := oO.preimage (continuous_subtype_val.comp H.symm.continuous)
    obtain ⟨B, oB, BG, ⟨L⟩⟩ := small_star G oG k (by
      show (H.symm _).1 ∈ O
      rw [← hk, H.symm_apply_apply]; exact hpO)
    have hne : R.Nonempty := ⟨_, (h ⟨p, hpO⟩).2⟩
    obtain ⟨V', fV', v', -, hv', ⟨T⟩⟩ := basic_is_named (S := R) hR hne 4 le_rfl 0
    -- the small star in the space without names, and in R
    let j : B → O := fun b => ⟨(H.symm b.1).1, BG b.2⟩
    have hj : IsOpenEmbedding j := by
      have h1 : IsOpenEmbedding fun b : B => (H.symm b.1).1 := hU.isOpenEmbedding_subtypeVal.comp (H.symm.isOpenEmbedding.comp oB.isOpenEmbedding_subtypeVal)
      exact IsOpenEmbedding.of_comp _ oO.isOpenEmbedding_subtypeVal h1
    have hJ : IsOpenEmbedding fun x : Star m => T.symm (h (j (L.symm x))) :=
      T.symm.isOpenEmbedding.comp (h.isOpenEmbedding.comp (hj.comp L.symm.isOpenEmbedding))
    exact ((theorem_B m hm.pos).1 hm 4 V' v' hv' _ hJ.isOpen_range).false hJ.isEmbedding.toHomeomorph.symm
  have np' : ∃ w, PT4.G.cl0 w = p ∧ ¬ Odd (Nat.card (MulAction.stabilizer (PT4.Grp.combAut v) (PT4.G.cl w))) := by
    by_contra q; push Not at q; exact np q
  obtain ⟨w, hw, ho⟩ := np'
  rw [Nat.not_odd_iff_even] at ho
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨σ, hσ⟩, h2⟩ := exists_prime_orderOf_dvd_card' (G := MulAction.stabilizer (PT4.Grp.combAut v) (PT4.G.cl w)) 2 ho.two_dvd
  have h3 : orderOf (σ : Equiv.Perm V) = 2 := by rw [Subgroup.orderOf_coe, ← h2]; exact (Subgroup.orderOf_mk _ _).symm
  have s1 : (σ : Equiv.Perm V) ≠ 1 := fun e => by rw [e, orderOf_one] at h3; omega
  have s2 : (σ : Equiv.Perm V) * σ = 1 := by rw [← pow_two, ← h3]; exact pow_orderOf_eq_one _
  have hiso : IsProjIso w.1 w.1 (σ : Equiv.Perm V) := Reflections.fixed_iso w σ hσ
  let φ : (Fin 1 → ℤˣ) →* Equiv.Perm V :=
    { toFun := fun u => if u 0 = 1 then 1 else σ
      map_one' := by simp
      map_mul' := fun a b => by
        rcases Int.units_eq_one_or (a 0) with ha | ha <;> rcases Int.units_eq_one_or (b 0) with hb | hb <;> simp [ha, hb, s2] }
  have φ1 : ∀ u, φ u = if u 0 = 1 then 1 else (σ : Equiv.Perm V) := fun _ => rfl
  have inj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun u hu => ?_
    rw [φ1] at hu
    split_ifs at hu with h4
    · funext i; rw [Subsingleton.elim i 0, h4]; rfl
    · exact absurd hu s1
  obtain ⟨-, ⟨w', χ, e1, e2, e3⟩, -⟩ := Reflections.diagonal_lemma hv w φ inj fun u => by
    rw [φ1]; split_ifs
    · exact Quotient.exact (rfl : PT4.G.cl w = PT4.G.cl w)
    · exact hiso
  let u : Fin 1 → ℤˣ := fun _ => -1
  have hu : φ u = (σ : Equiv.Perm V) := by rw [φ1, ite_eq_right (by decide)]
  have e4 : ∀ a i, w'.1 ((σ : Equiv.Perm V) a) i = ((χ u i : ℤ) : ℝ) * w'.1 a i := fun a i => by rw [← hu]; exact e3 u a i
  have hc' : PT4.G.cl w' = PT4.G.cl w := e1
  refine ⟨w', σ, ?_, σ.2, s1, s2, Reflections.fixed_iso w' σ (by rw [hc']; exact hσ), χ u, fun h5 => ?_, e4⟩
  · rw [← hw]
    have : IsProjIso w'.1 w.1 (Equiv.refl V) := PT4.G.cl_eq.1 hc'
    exact Quot.sound ⟨_, this⟩
  · have := congrFun (e2 (h5.trans (map_one χ).symm)) 0
    exact absurd this (by decide)

/-- **The example after it.** An end point of [0,1] has an open neighbourhood that is a star with one leg and with its centre at this point.
HAND PROOF. The neighbourhood of 0 is [0,1), and that of 1 is (0,1] with the parameter 1 - t. -/
theorem end_point_is_centre (e : Icc (0 : ℝ) 1) (he : (e : ℝ) = 0 ∨ (e : ℝ) = 1) :
    ∃ (U : Set (Icc (0 : ℝ) 1)) (_ : IsOpen U) (h : e ∈ U) (H : U ≃ₜ Star 1), H ⟨e, h⟩ = Quot.mk _ (0, ⟨0, le_rfl, one_pos⟩) := by
  have key : ∃ (U : Set (Icc (0 : ℝ) 1)) (_ : IsOpen U) (h : e ∈ U) (H : U ≃ₜ Ico (0 : ℝ) 1), (H ⟨e, h⟩ : ℝ) = 0 := by
    rcases he with he | he
    · refine ⟨{x | (x : ℝ) < 1}, isOpen_lt continuous_subtype_val continuous_const, by show (e : ℝ) < 1; rw [he]; exact one_pos,
        ⟨⟨fun x => ⟨x.1.1, x.1.2.1, x.2⟩, fun t => ⟨⟨t.1, t.2.1, t.2.2.le⟩, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩, by fun_prop, by fun_prop⟩, he⟩
    · refine ⟨{x | 0 < (x : ℝ)}, isOpen_lt continuous_const continuous_subtype_val, by show 0 < (e : ℝ); rw [he]; exact one_pos,
        ⟨⟨fun x => ⟨1 - x.1.1, sub_nonneg.2 x.1.2.2, sub_lt_self _ x.2⟩, fun t => ⟨⟨1 - t.1, sub_nonneg.2 t.2.2.le, sub_le_self _ t.2.1⟩, sub_pos.2 t.2.2⟩, fun x => Subtype.ext (Subtype.ext (sub_sub_cancel _ _)), fun t => Subtype.ext (sub_sub_cancel _ _)⟩, by fun_prop, by fun_prop⟩, ?_⟩
      show 1 - (e : ℝ) = 0
      rw [he, sub_self]
  obtain ⟨U, oU, h, H, hH⟩ := key
  let K : Star 1 ≃ₜ Ico (0 : ℝ) 1 :=
    { toFun := Quot.lift (fun p => p.2) (by
        rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨h, h'⟩)
        · exact congrArg Prod.snd h
        · exact Subtype.ext (h.trans h'.symm))
      invFun := fun x => Quot.mk _ (0, x)
      left_inv := by rintro ⟨i, x⟩; exact congrArg (Quot.mk _) (Prod.ext (Subsingleton.elim _ _) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift _ continuous_snd
      continuous_invFun := continuous_quot_mk.comp (by fun_prop) }
  refine ⟨U, oU, h, H.trans K.symm, ?_⟩
  exact congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext hH))

/-! ## Actions with odd stabilizers -/

/-- The two quotient spaces of an action are homeomorphic: orbits as classes of the relation "g y = y' for some g", and the orbit space of Mathlib. -/
theorem orbit_spaces {A S : Type} [Group A] [TopologicalSpace S] [MulAction A S] : Nonempty (OrbitSpace A S ≃ₜ MulAction.orbitRel.Quotient A S) :=
  ⟨{ toFun := Quot.lift (fun y => Quotient.mk (MulAction.orbitRel A S) y) fun a b ⟨g, hg⟩ => (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)).symm
     invFun := Quotient.lift (s := MulAction.orbitRel A S) (fun y => Quot.mk _ y) fun a b hab => by
       obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
       exact (Quot.sound ⟨g, hg⟩).symm
     left_inv := by rintro ⟨y⟩; rfl
     right_inv := fun x => by obtain ⟨y, rfl⟩ := Quotient.exists_rep x; rfl
     continuous_toFun := continuous_quot_lift _ continuous_quotient_mk'
     continuous_invFun := Continuous.quotient_lift continuous_quot_mk _ }⟩

/-- **Free actions, and actions of groups of odd order, give no new space.** Let a finite group A act on a basic set S by basic maps. Suppose that the action is free, or that A has odd order, or only that each stabilizer has odd order. Then S/A is homeomorphic to a basic set, and if S is not empty, S/A is homeomorphic to the shape space with names of a d-polytope with more than N vertices, for each d ≥ 4 and each N.
HAND PROOF. See the head of the file. -/
theorem odd_actions (A : Type) [Group A] [Finite A] (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction A S] (hS : IsBasic S) (hA : ActsByBasicMaps A S)
    (h : (∀ (g : A) (y : S), g • y = y → g = 1) ∨ Odd (Nat.card A) ∨ ∀ y : S, Odd (Nat.card (MulAction.stabilizer A y))) :
    (∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)), IsBasic R ∧ Nonempty (OrbitSpace A S ≃ₜ R)) ∧
    (S.Nonempty → ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ OrbitSpace A S)) := by
  have odd : ∀ y : S, Odd (Nat.card (MulAction.stabilizer A y)) := by
    rcases h with h | h | h
    · intro y
      have : MulAction.stabilizer A y = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun g hg => h g y hg
      rw [this, Subgroup.card_bot]; exact odd_one
    · exact fun y => h.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)
    · exact h
  obtain ⟨-, κ, fκ, R, hR, ⟨f⟩⟩ := Reflections.odd_part_basic (A := A) (S := S) hA
  obtain ⟨K⟩ := orbit_spaces (A := A) (S := S)
  let f' : OrbitSpace A S ≃ₜ R := K.trans (((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (Set.eq_univ_of_forall fun c y _ => odd y).symm)).trans f)
  refine ⟨⟨κ, inferInstance, R, hR, ⟨f'⟩⟩, fun ⟨y, hy⟩ d hd N => ?_⟩
  obtain ⟨V, fV, v, h1, h2, ⟨T⟩⟩ := basic_is_named (S := R) hR ⟨_, (f' (Quot.mk _ ⟨y, hy⟩)).2⟩ d hd N
  exact ⟨V, fV, v, h1, h2, ⟨T.trans f'.symm⟩⟩

/-- **The same for shapes.** Let P be a polytope of any dimension. Suppose that only the identity among its automorphisms fixes a class with names, or that its automorphism group has odd order. Then the space without names of P is homeomorphic to the space with names of an e-polytope with more than N vertices, for each e ≥ 4 and each N.
HAND PROOF. `odd_part_shape` and `basic_is_named`. An automorphism fixes the class of w if and only if it is induced by a projective map of w to itself. -/
theorem odd_shapes {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v)
    (h : (∀ (w : Realization v) (s : Equiv.Perm V), IsProjIso w.1 w.1 s → s = 1) ∨ Odd (Nat.card (Aut v))) (e : ℕ) (he : 4 ≤ e) (N : ℕ) :
    ∃ (V' : Type) (_ : Fintype V') (v' : V' → Fin e → ℝ), N < Fintype.card V' ∧ IsPolytope v' ∧ Nonempty (ShapeSpace v' ≃ₜ ShapeSpace₀ v) := by
  obtain ⟨-, κ, fκ, R, hR, ⟨f⟩⟩ := Reflections.odd_part_shape (v := v) hv
  have all : ∀ c : PT4.G.Cls0 v, ∀ w, PT4.G.cl0 w = c → Odd (Nat.card (MulAction.stabilizer (PT4.Grp.combAut v) (PT4.G.cl w))) := by
    intro c w _
    rcases h with h | h
    · have : MulAction.stabilizer (PT4.Grp.combAut v) (PT4.G.cl w) = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun g hg => Subtype.ext (h w _ (Reflections.fixed_iso w g hg))
      rw [this, Subgroup.card_bot]; exact odd_one
    · exact Odd.of_dvd_nat (show Odd (Nat.card (PT4.Grp.combAut v)) from h) (Subgroup.card_subgroup_dvd_card _)
  let f' : PT4.G.Cls0 v ≃ₜ R := ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (Set.eq_univ_of_forall all).symm)).trans f
  obtain ⟨V', fV', v', h1, h2, ⟨T⟩⟩ := basic_is_named (S := R) hR ⟨_, (f' (PT4.G.cl0 ⟨v, hv, fun Z => by simp⟩)).2⟩ e he N
  exact ⟨V', fV', v', h1, h2, ⟨T.trans f'.symm⟩⟩

end NamelessShapes.PrintedSentences

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimThree.Count
public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

DIMENSION FOUR IS THE LEAST.

With names: one representative of each class gives the countable set `Few`. Without names (`few_of_unnamed`): take one representative of each class and all its renamings that realize P with the given names; there are finitely many renamings, so the set is countable, and it meets each class with names. k classes in dimension 4: PT4.Cls.k_classes, imported; its k polytopes with one set of names are a list of all classes without repetition.

2. Hand proof, as Lean uses it **Lemma A** (`core`). Let a_j (j in J) span E, let a'_j span E', dim E = dim E' = D, #J <= D + 1. A valid zero set of a is {j : f(a_j) = 0} for a form f with f(a_j) >= 0 for all j. If a and a' have the same valid zero sets, there are a linear bijection g and k_j > 0 with g(a_j) = k_j a'_j. Proof. For #J = D both are bases. For #J = D + 1 there is one relation c of a, and one relation c' of a', up to factors. A function y is a list of values f(a_j) exactly if sum c_j y_j = 0. So c_j = 0 iff J - {j} is a valid zero set; and for c_j, c_k not 0, c_j c_k < 0 iff J - {j,k} is a valid zero set (y_j = |c_k|, y_k = |c_j|). So the signs of c and c' agree up to one common sign. Choose i with c_i not 0, k_j = (c'_j c_i)/(c_j c'_i) > 0 if c_j is not 0, k_j = 1 if c_j = 0. Then sum c_j k_j a'_j = 0, and g exists.

**Lemma B** (`few_vertices`, `few_facets`). Vertices: a_j = (1, v_j), D = d + 1; valid zero sets = faces. Facets: a_F = the facet form in the dual space. A point x with a_F(x) >= 0 for all F is a combination of the (1, v_i) with coefficients >= 0, so the valid zero sets are {F : A in F} for sets A of vertices. These depend on the incidences only. The transposed bijection carries (1, v_i) to a positive multiple of (1, w_i), because a vertex is the only point ray on all its facets.

**Lemma C** (`dim_cover`). Countably many C1 images of R^p cover a neighbourhood in R^q only if q <= p (Hausdorff dimension).

**d = 3.** N = number of incident pairs. The incidence equations are independent at each 3-polytope and N + 4 <= 2 (f0 + f2). So near P the solutions form a set that maps onto a neighbourhood in a space of dimension >= 4 f0 + 4 f2 - N; each solution is a realization. With countably many classes this set lies in countably many images of a space of dimension 16 + (f0 - 1) + f2. Lemma C: f0 + f2 <= 11. So f0 <= 5 or f2 <= 5, and Lemma B with d = 3 ends the proof.

**d <= 2, and simplicial.** If each facet has d vertices, all small moves of the vertices keep the face lattice (the facet forms are determinants). Lemma C: (d + 1) f0 <= (d + 1)^2 + f0 - 1, so f0 <= d + 2; Lemma B. For d <= 2 each facet has d vertices, because three vertices are independent.

**Without names.** A representative of each class and all its renamings are a countable set that meets each class with names.

**k classes for d = 4.** Imported: PT4.Cls.k_classes.

Notes on the statements. `Classes v` = the set of all w : names -> R^d that are the vertices of a polytope (PU6.IsPolytope: in convex position, affine span R^d) with the same faces (PU6.IsCombIso, identity on the names), modulo PU6.IsProjIso with the identity: one projective map, positive denominator on the polytope, carries each vertex to the vertex with the same name; reflections are allowed. `UClasses v`: the same set modulo projective maps that may permute the names. Each polytope with an isomorphic face lattice is, after a choice of names, a member of this set, so UClasses are the classes without names. Nat.card is 0 for an infinite type; `never_k` treats this case. `least_dim` speaks of classes WITH names; for classes without names only the lower half (`never_k`) is here. Witnesses: `quadrangle` (one class), `pentagon` (uncountably many). NOT HERE: the shape and the dimension of the space of classes. No hypothesis but the listed ones, no cited theorem.

=== STATEMENTS
* Real, named, unnamed, Classes, UClasses, few_of_unnamed, unique_iff, facet_card, one_or_uncountable, never_k, pentagon : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the index i is the name of the vertex. A face is the set of the names of the vertices on which an affine form that is >= 0 on all vertices is 0. A facet is a face of dimension d - 1. "v is projectively equivalent to w by s", s a bijection of the names: a projective map defined on the whole first polytope (positive factors) carries each v_i to w_s(i); reflections are allowed. v is projectively unique if for EVERY d-polytope w and EVERY isomorphism s of the face lattice of v onto that of w, v is projectively equivalent to w by s. A realization of v is a d-polytope with the same names and the same faces. The classes WITH names of v: the realizations, two of them in one class if they are projectively equivalent by the identity. The classes WITHOUT names: the same realizations, two of them in one class if they are projectively equivalent by some bijection of the names. Each polytope with an isomorphic face lattice is a realization after a choice of names.
* proj_face : Projectively equivalent polytopes have the same faces
-/

/-! # Dim three

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

set_option linter.unusedSectionVars false

namespace PT4.Dim3

open PT4Fin

section classes

variable {ι : Type} {d : ℕ}

/-- the realizations of the face lattice of v, with the same names of the vertices -/
def Real (v : ι → Fin d → ℝ) : Type := {w : ι → Fin d → ℝ // PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl ι)}

theorem proj_refl (w : ι → Fin d → ℝ) : PU6.IsProjIso w w (Equiv.refl ι) := ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩

theorem proj_symm {u w : ι → Fin d → ℝ} {σ : ι ≃ ι} (h : PU6.IsProjIso u w σ) : PU6.IsProjIso w u σ.symm := by
  obtain ⟨g, k, hg⟩ := h
  refine ⟨g.symm, fun i => (k (σ.symm i))⁻¹, fun i => ⟨inv_pos.2 (hg _).1, ?_⟩⟩
  have := (hg (σ.symm i)).2
  rw [Equiv.apply_symm_apply] at this
  rw [LinearEquiv.symm_apply_eq, map_smul, this, smul_smul, inv_mul_cancel₀ (hg _).1.ne', one_smul]

theorem proj_trans {u w x : ι → Fin d → ℝ} {σ τ : ι ≃ ι} (h : PU6.IsProjIso u w σ) (h' : PU6.IsProjIso w x τ) : PU6.IsProjIso u x (σ.trans τ) := by
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨g', k', hg'⟩ := h'
  refine ⟨g.trans g', fun i => k i * k' (σ i), fun i => ⟨mul_pos (hg i).1 (hg' _).1, ?_⟩⟩
  rw [LinearEquiv.trans_apply, (hg i).2, map_smul, (hg' _).2, smul_smul]; rfl

/-- projectively equivalent with names -/
def named (v : ι → Fin d → ℝ) : Setoid (Real v) where
  r a b := PU6.IsProjIso a.1 b.1 (Equiv.refl ι)
  iseqv := ⟨fun a => proj_refl a.1, fun h => proj_symm h, fun h h' => proj_trans h h'⟩

/-- projectively equivalent, the names of the vertices are free -/
def unnamed (v : ι → Fin d → ℝ) : Setoid (Real v) where
  r a b := ∃ σ : ι ≃ ι, PU6.IsProjIso a.1 b.1 σ
  iseqv := ⟨fun a => ⟨_, proj_refl a.1⟩, fun ⟨_, h⟩ => ⟨_, proj_symm h⟩, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, proj_trans h h'⟩⟩

/-- the projective classes of realizations with names -/
def Classes (v : ι → Fin d → ℝ) : Type := Quotient (named v)

/-- the projective classes of realizations without names -/
def UClasses (v : ι → Fin d → ℝ) : Type := Quotient (unnamed v)

theorem comb_refl (v : ι → Fin d → ℝ) : PU6.IsCombIso v v (Equiv.refl ι) := fun Z => by rw [Equiv.coe_refl, Set.image_id]

/-- projectively equivalent polytopes have the same faces -/
theorem proj_face {u w : ι → Fin d → ℝ} (h : PU6.IsProjIso u w (Equiv.refl ι)) (Z : Set ι) (hZ : IsFace w Z) : IsFace u Z := by
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨f, h1, h2⟩ := (face_iff w Z).1 hZ
  have e : ∀ i, f (g (1, u i)) = k i * f (1, w i) := fun i => by rw [(hg i).2, map_smul, smul_eq_mul]; rfl
  refine (face_iff u Z).2 ⟨f ∘ₗ g.toLinearMap, fun i => ?_, ?_⟩
  · show 0 ≤ f (g (1, u i)); rw [e]; exact mul_nonneg (hg i).1.le (h1 i)
  · rw [h2]; ext i
    show f (1, w i) = 0 ↔ f (g (1, u i)) = 0
    rw [e, mul_eq_zero, or_iff_right (hg i).1.ne']

/-- countably many classes without names: countably many realizations meet each class with names -/
theorem few_of_unnamed [Fintype ι] (v : ι → Fin d → ℝ) (h : Countable (UClasses v)) : Few v := by
  classical
  let r : UClasses v → Real v := fun q => @Quotient.out _ (unnamed v) q
  refine ⟨(Set.range fun p : UClasses v × (ι ≃ ι) => (r p.1).1 ∘ p.2) ∩ {c | Rz v c}, (Set.countable_range _).mono Set.inter_subset_left, fun c hc => hc.2, fun w hw => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ι ≃ ι, PU6.IsProjIso (r (@Quotient.mk _ (unnamed v) ⟨w, hw⟩)).1 w σ := @Quotient.mk_out _ (unnamed v) ⟨w, hw⟩
  let c := (r (@Quotient.mk _ (unnamed v) ⟨w, hw⟩)).1 ∘ σ.symm
  have hcw : PU6.IsProjIso c w (Equiv.refl ι) := by
    obtain ⟨g, k, hg⟩ := hσ
    refine ⟨g, fun i => k (σ.symm i), fun i => ⟨(hg _).1, ?_⟩⟩
    have := (hg (σ.symm i)).2
    rw [Equiv.apply_symm_apply] at this
    exact this
  refine ⟨c, ⟨⟨(_, σ.symm), rfl⟩, poly_comp _ _ (r _).2.1, fun Z => ?_⟩, hcw⟩
  have h1 := hw.2 Z
  rw [Equiv.coe_refl, Set.image_id] at h1 ⊢
  exact h1.trans ⟨proj_face hcw Z, proj_face (proj_symm hcw) Z⟩

theorem few_of_named [Fintype ι] (v : ι → Fin d → ℝ) (h : Countable (Classes v)) : Few v := by
  let r : Classes v → Real v := fun q => @Quotient.out _ (named v) q
  exact ⟨Set.range fun q => (r q).1, Set.countable_range _, by rintro _ ⟨q, rfl⟩; exact (r q).2, fun w hw =>
    ⟨_, ⟨@Quotient.mk _ (named v) ⟨w, hw⟩, rfl⟩, @Quotient.mk_out _ (named v) ⟨w, hw⟩⟩⟩

/-- projectively unique: exactly one class with names -/
theorem unique_iff [Fintype ι] (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v) : PU6.ProjectivelyUnique v ↔ Nat.card (Classes v) = 1 := by
  constructor
  · intro h
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨@Quotient.mk _ (named v) ⟨v, hv, comb_refl v⟩⟩⟩
    induction a using Quotient.ind with | _ a => ?_
    induction b using Quotient.ind with | _ b => ?_
    exact @Quotient.sound _ (named v) a b (proj_trans (proj_symm (h ι a.1 a.2.1 _ a.2.2)) (h ι b.1 b.2.1 _ b.2.2))
  · intro h
    obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.1 h
    exact pu_of_refl v fun w hw hc => @Quotient.exact _ (named v) ⟨v, hv, comb_refl v⟩ ⟨w, hw, hc⟩ (hs.elim _ _)

end classes

section low

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- in dimension at most two each facet has d vertices -/
theorem facet_card (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v) (hd : d ≤ 2) (F : Fct v) : F.1.ncard = d := by
  classical
  let A : Finset ι := Finset.univ.filter fun i => i ∈ F.1
  have hA : (A : Set ι) = F.1 := by ext i; simp [A]
  have key : ∀ S : Finset ι, S ⊆ A → S.card ≤ 3 → S.card ≤ d := fun S hSA hS => by
    have li : LinearIndependent ℝ fun i : S => hom v i.1 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := PT4.Pu3.indep_points v hv.2 S hS (fun j => if h : j ∈ S then g ⟨j, h⟩ else 0) (by
        rw [← Finset.sum_coe_sort S, ← hg]
        exact Finset.sum_congr rfl fun j _ => by simp) i.1 i.2
      simpa using h1
    have h2 := finrank_span_eq_card li
    rw [Fintype.card_coe] at h2
    rw [← h2]
    refine le_trans ?_ F.2.2.le
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, by rw [← hA]; exact hSA i.2, rfl⟩
  have h1 : d ≤ A.card := by
    have h := finrank_span_finset_le_card (R := ℝ) (A.image (hom v))
    rw [Finset.coe_image, hA, Set.finrank, F.2.2] at h
    exact h.trans Finset.card_image_le
  have h2 : A.card ≤ d := by
    by_contra h
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ A.card by omega)
    have := key S hS (by omega)
    omega
  rw [← hA, Set.ncard_coe_finset]; omega

theorem low_few (hd : d ≤ 3) (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v) (h : Few v) : PU6.ProjectivelyUnique v := by
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · exact simplicial v hv (facet_card v hv (by omega)) h
  · obtain rfl : d = 3 := by omega
    exact three hv h

/-- the number of the classes is one or uncountable -/
theorem one_or_uncountable (hd : d ≤ 3) (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v) : Nat.card (Classes v) = 1 ∨ (Uncountable (Classes v) ∧ Uncountable (UClasses v)) := by
  by_cases h : PU6.ProjectivelyUnique v
  · exact .inl ((unique_iff v hv).1 h)
  · refine .inr ⟨?_, ?_⟩
    · by_contra h'; rw [not_uncountable_iff] at h'; exact h (low_few hd v hv (few_of_named v h'))
    · by_contra h'; rw [not_uncountable_iff] at h'; exact h (low_few hd v hv (few_of_unnamed v h'))

/-- never exactly k >= 2 classes, with or without names -/
theorem never_k (hd : d ≤ 3) (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v) (k : ℕ) (hk : 2 ≤ k) : Nat.card (Classes v) ≠ k ∧ Nat.card (UClasses v) ≠ k := by
  rcases one_or_uncountable hd v hv with h | ⟨h, h'⟩
  · refine ⟨by omega, fun h2 => ?_⟩
    obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.1 h
    have : Subsingleton (UClasses v) := ⟨fun a b => by
      induction a using Quotient.ind with | _ a => ?_
      induction b using Quotient.ind with | _ b => ?_
      exact @Quotient.sound _ (unnamed v) a b ⟨_, @Quotient.exact _ (named v) a b (hs.elim _ _)⟩⟩
    have := Finite.card_le_one_iff_subsingleton (α := UClasses v) |>.2 this
    omega
  · have : Infinite (Classes v) := inferInstance
    have : Infinite (UClasses v) := inferInstance
    exact ⟨by rw [Nat.card_eq_zero_of_infinite]; omega, by rw [Nat.card_eq_zero_of_infinite]; omega⟩

end low

/-! ## 3. Witnesses -/
/-- n points on the parabola -/
def par (n : ℕ) : Fin n → Fin 2 → ℝ := fun i => ![(i : ℝ), (i : ℝ) ^ 2]

theorem par_poly (n : ℕ) (hn : 3 ≤ n) : PU6.IsPolytope (par n) := by
  refine ⟨affine_of_span _ ?_, convexIndependent_of_faces _ fun j => ⟨(j : ℝ) ^ 2, ![-2 * (j : ℝ), 1], fun i => ?_, ?_⟩⟩
  · by_contra hne
    obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h : ∀ i : Fin n, φ (1, par n i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
    have e0 := h ⟨0, by omega⟩
    have e1 := h ⟨1, by omega⟩
    have e2 := h ⟨2, by omega⟩
    rw [dual_coord] at e0 e1 e2
    simp [par, Fin.sum_univ_two] at e0 e1 e2
    refine h0 (LinearMap.ext fun z => ?_)
    have a1 : φ (0, Pi.single 0 1) = 0 := by linarith
    have a2 : φ (0, Pi.single 1 1) = 0 := by linarith
    obtain ⟨t, u⟩ := z
    rw [dual_coord, Fin.sum_univ_two, e0, a1, a2]; simp
  · have : (j : ℝ) ^ 2 + ∑ k, (![-2 * (j : ℝ), 1] : Fin 2 → ℝ) k * par n i k = ((i : ℝ) - j) ^ 2 := by simp [par, Fin.sum_univ_two]; ring
    rw [this]; positivity
  · ext i
    have : (j : ℝ) ^ 2 + ∑ k, (![-2 * (j : ℝ), 1] : Fin 2 → ℝ) k * par n i k = ((i : ℝ) - j) ^ 2 := by simp [par, Fin.sum_univ_two]; ring
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, this]
    rw [sq_eq_zero_iff, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]

/-- the other case occurs: a pentagon has uncountably many classes -/
theorem pentagon : Uncountable (Classes (par 5)) := by
  by_contra h
  rw [not_uncountable_iff] at h
  have := bound_s _ (par_poly 5 (by omega)) (facet_card _ (par_poly 5 (by omega)) le_rfl) (few_of_named _ h)
  simp at this

end PT4.Dim3

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionFreeGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Theorem D with a clause on the named vertices

=== HAND PROOF
`block r` is the list of the points `0`, `(1,…,1)`, `e_1, …, e_r` of `ℝ^r`. For `r ≥ 2` it is the list of the vertices of an `r`-polytope: each of these points is the only maximum of a linear form on the list. It has `r + 2` points, and the only linear relation of the vectors `(1, x)` has no zero coefficient. So a linear map with each of these vectors as an eigenvector is a multiple of the
identity on their span (`mark_scalar`): compare the images of the two sides of the relation.
`two_blocks`: let two disjoint faces of a `(r+1)`-polytope be projectively equivalent to `block r`. A linear map with all vectors `(1, w_a)` as eigenvectors is a multiple `c` of the identity on the span of the first face and a multiple `c'` on the span of the second. Both spans have dimension `r + 1` in a space of dimension `r + 2 ≥ 4`, so they meet in a non-zero vector, and `c = c'`. The two spans are
different, since the faces are disjoint and proper; so they generate the space.
`theorem_D_names`: add to the marked faces of Theorem D two copies of `G` with the polytope `block (d-1)` at each place. `G` acts on them by left multiplication, so only `1` fixes one of them. Theorem D gives `P`, and `two_blocks` gives the clause.
`projective_symmetries`: let `g` be a projective map that permutes the vertices of `W(y)` by `σ`. Then `σ` is an automorphism, `σ = s(h)`. It fixes the class of `W(y)`, so `h y = y`, and `ρ(h)` permutes the vertices of `W(y)` in the same way. The composition of `g` with the inverse of `ρ(h)` fixes each named vertex; by the clause it is the identity.

=== FIDELITY
`NamesDetermine v`: for each realization `w` of the polytope, a linear map `g` of `ℝ × ℝ^d` with `g(1, w_a) = k_a (1, w_a)` for all names `a` is a multiple of the identity; so a projective map that fixes each named vertex is the identity. `theorem_D_names` has the hypotheses and the conclusions of Theorem D, word for word, and this clause. `projective_symmetries`: `g` is an invertible linear map of
`ℝ × ℝ^d` with positive factors at the vertices of `W(y)`, that is an admissible projective map; conclusion: `g` is a positive multiple of `(t, x) ↦ (t, ρ(h) x)` for some `h` in `G` with `h y = y`. The clause is a new conclusion for the polytopes that are constructed; a pyramid does not have it.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `theorem_D_names` WEAKER than Theorem D: missing: the marked faces whose coordinates are basic maps and not regular functions. All else is the same, with part (iv). `theorem_D_basic_marks` in `BasicMarks.lean` is the printed form.
* `projective_symmetries` WEAKER than the projective form of Corollary 1.2: missing: if `g y = y`, then `g` takes the vertex set of `W(y)` onto itself (this is Theorem D (ii) at this point).
-/


open Module Set

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

section block

/-- the names of the block: the point `0`, the point `(1,…,1)` and the unit vectors -/
abbrev BN (r : ℕ) : Type := Option (Option (Fin r))

/-- the block: a polytope of dimension `r ≥ 2` with `r + 2` vertices -/
def block (r : ℕ) : BN r → Fin r → ℝ
  | none => 0
  | some none => fun _ => 1
  | some (some i) => Pi.single i 1

theorem block_polytope {r : ℕ} (hr : 2 ≤ r) : IsPolytope (block r) := by
  classical
  constructor
  · refine top_le_iff.1 fun x _ => ?_
    have h0 : (0 : Fin r → ℝ) ∈ affineSpan ℝ (Set.range (block r)) := subset_affineSpan ℝ _ ⟨none, rfl⟩
    have hi : ∀ i, (Pi.single i (1 : ℝ) : Fin r → ℝ) ∈ affineSpan ℝ (Set.range (block r)) := fun i => subset_affineSpan ℝ _ ⟨some (some i), rfl⟩
    have hd : (affineSpan ℝ (Set.range (block r))).direction = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← (Pi.basisFun ℝ (Fin r)).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have := AffineSubspace.vsub_mem_direction (hi i) h0
      simpa using this
    have := AffineSubspace.vadd_mem_of_mem_direction (by rw [hd]; exact Submodule.mem_top : x ∈ _) h0
    simpa using this
  · refine PT4.Syd.ci_face fun a => ?_
    have cs : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rcases a with _ | _ | i
    · refine ⟨0, fun _ => 1, fun a => ?_, Set.ext fun a => ?_⟩
      · rcases a with _ | _ | j <;> simp [block]
      · rcases a with _ | _ | j <;> simp [block]
        omega
    · refine ⟨r, fun _ => -1, fun a => ?_, Set.ext fun a => ?_⟩
      · rcases a with _ | _ | j
        · simp [block]
        · simp [block]
        · simp [block]; linarith
      · rcases a with _ | _ | j <;> simp [block]
        · omega
        · intro h; linarith
    · have e : ∀ j, ∑ k, (if k = i then (-1 : ℝ) else 1) * (Pi.single j 1 : Fin r → ℝ) k = if j = i then -1 else 1 := fun j => by
        rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero]) (by simp), Pi.single_eq_same, mul_one]
      have e2 : ∑ k : Fin r, (if k = i then (-1 : ℝ) else 1) = r - 2 := by
        have : ∀ k : Fin r, (if k = i then (-1 : ℝ) else 1) = 1 - if k = i then 2 else 0 := fun k => by split_ifs <;> norm_num
        simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; simp
      have v0 : (1 : ℝ) + ∑ k, (if k = i then (-1 : ℝ) else 1) * block r none k = 1 := by simp [block]
      have v1 : (1 : ℝ) + ∑ k, (if k = i then (-1 : ℝ) else 1) * block r (some none) k = r - 1 := by
        show (1 : ℝ) + ∑ k, (if k = i then (-1 : ℝ) else 1) * 1 = _
        simp only [mul_one]; rw [e2]; ring
      have v2 : ∀ j, (1 : ℝ) + ∑ k, (if k = i then (-1 : ℝ) else 1) * block r (some (some j)) k = if j = i then 0 else 2 := fun j => by
        show (1 : ℝ) + ∑ k, (if k = i then (-1 : ℝ) else 1) * (Pi.single j 1 : Fin r → ℝ) k = _
        rw [e]; split_ifs <;> norm_num
      refine ⟨1, fun k => if k = i then -1 else 1, fun a => ?_, Set.ext fun a => ?_⟩
      · rcases a with _ | _ | j
        · rw [v0]; norm_num
        · rw [v1]; linarith
        · rw [v2]; split_ifs <;> norm_num
      · show _ ↔ (1 : ℝ) + _ = 0
        rcases a with _ | _ | j
        · rw [v0]; simp
        · rw [v1]
          exact ⟨fun h => by simp at h, fun h => by linarith⟩
        · rw [v2]
          by_cases h : j = i <;> simp [h]

theorem block_rational (r : ℕ) (i : BN r) (a : Fin r) : ∃ c : ℚ, block r i a = c := by
  classical
  rcases i with _ | _ | l
  · exact ⟨0, by simp [block]⟩
  · exact ⟨1, by simp [block]⟩
  · by_cases q : a = l
    · exact ⟨1, by simp [block, q]⟩
    · exact ⟨0, by simp [block, q]⟩

variable {V : Type} {r d : ℕ}

/-- a linear map that keeps the lines of the vertices of a marked block is a multiple of the identity on the span of the block -/
theorem mark_scalar (hr : 2 ≤ r) {w : V → Fin d → ℝ} {e : BN r → V} (h : IsMarkedFace (block r) w e) (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ)
    (hg : ∀ a, g (1, w a) = k a • (1, w a)) :
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : ℝ) (q : BN r → ℝ), Function.Injective φ ∧ (∀ z, g (φ z) = c • φ z) ∧ (∀ i, q i ≠ 0 ∧ φ (1, block r i) = q i • (1, w (e i))) := by
  obtain ⟨-, -, φ, q, hφ, hq⟩ := h
  have g1 : ∀ i, g (φ (1, block r i)) = k (e i) • φ (1, block r i) := fun i => by
    rw [(hq i).2, map_smul, hg, smul_comm]
  have rel : ((1, block r (some none)) : ℝ × (Fin r → ℝ)) + ((r : ℝ) - 1) • (1, block r none) = ∑ i, (1, block r (some (some i))) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, block, Pi.single_apply]
  have r2 := congrArg (fun z => g (φ z)) rel
  simp only [map_add, map_smul, map_sum, g1] at r2
  have r3 : φ (k (e (some none)) • (1, block r (some none)) + ((r : ℝ) - 1) • k (e none) • (1, block r none)) = φ (∑ i, k (e (some (some i))) • (1, block r (some (some i)))) := by
    simp only [map_add, map_smul, map_sum]; exact r2
  have r4 := hφ r3
  have e1 : ∀ i, k (e (some (some i))) = k (e (some none)) := fun i => by
    have := congrFun (congrArg Prod.snd r4) i
    simp [Prod.snd_sum, block, Pi.single_apply] at this
    exact this.symm
  have cs : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have e0 : k (e none) = k (e (some none)) := by
    have := congrArg Prod.fst r4
    simp only [e1] at this
    simp [Prod.fst_sum] at this
    have h : ((r : ℝ) - 1) * (k (e none) - k (e (some none))) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h with h | h <;> linarith
  refine ⟨φ, k (e (some none)), q, hφ, fun z => ?_, fun i => ⟨(hq i).1.ne', (hq i).2⟩⟩
  have hz : z = (z.1 - ∑ i, z.2 i) • (1, block r none) + ∑ i, z.2 i • (1, block r (some (some i))) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, block, Pi.single_apply]
  have : g (φ z) = k (e (some none)) • φ ((z.1 - ∑ i, z.2 i) • (1, block r none) + ∑ i, z.2 i • (1, block r (some (some i)))) := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, map_sum, g1, e0, e1, smul_add, Finset.smul_sum]
    congr 1
    · rw [smul_comm]
    · exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [this, ← hz]

/-- **Two disjoint marked blocks of dimension `d - 1`.** Then only the multiples of the identity keep the lines of all vertices. -/
theorem two_blocks (hr : 2 ≤ r) {w : V → Fin (r + 1) → ℝ} {e e' : BN r → V} (h : IsMarkedFace (block r) w e) (h' : IsMarkedFace (block r) w e') (hd : Disjoint (Set.range e) (Set.range e'))
    (g : (ℝ × (Fin (r + 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 1) → ℝ))) (k : V → ℝ) (hg : ∀ a, g (1, w a) = k a • (1, w a)) : ∃ c : ℝ, ∀ z, g z = c • z := by
  obtain ⟨φ, c, q, h1, h2, h3⟩ := mark_scalar hr h g k hg
  obtain ⟨φ', c', q', h1', h2', h3'⟩ := mark_scalar hr h' g k hg
  let M := LinearMap.range φ
  let M' := LinearMap.range φ'
  have fE : ∀ m : ℕ, finrank ℝ (ℝ × (Fin m → ℝ)) = m + 1 := fun m => by simp [add_comm]
  have d1 : finrank ℝ M = r + 1 := (LinearMap.finrank_range_of_inj h1).trans (fE r)
  have d2 : finrank ℝ M' = r + 1 := (LinearMap.finrank_range_of_inj h1').trans (fE r)
  -- the two hyperplanes are different
  obtain ⟨b, a, f0, f1⟩ := h.2.1
  let F : (ℝ × (Fin (r + 1) → ℝ)) →ₗ[ℝ] ℝ := b • LinearMap.fst ℝ ℝ (Fin (r + 1) → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin (r + 1) → ℝ)
  have Fv : ∀ x, F (1, x) = b + ∑ k, a k * x k := fun x => by
    show b * 1 + (∑ k, a k • (LinearMap.proj k : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℝ)) x = _
    simp
  have Fz : ∀ i, i ∈ Set.range e ↔ F (1, w i) = 0 := fun i => by rw [Fv, f1]; rfl
  have FM : M ≤ LinearMap.ker F := by
    rintro _ ⟨z, rfl⟩
    have hz : z = (z.1 - ∑ i, z.2 i) • (1, block r none) + ∑ i, z.2 i • (1, block r (some (some i))) := by
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, block, Pi.single_apply]
    have v : ∀ i, F (φ (1, block r i)) = 0 := fun i => by rw [(h3 i).2, map_smul, (Fz (e i)).1 ⟨i, rfl⟩, smul_zero]
    rw [LinearMap.mem_ker, hz]
    simp only [map_add, map_smul, map_sum, v, smul_zero, Finset.sum_const_zero, add_zero]
  have ne : ¬ M' ≤ M := fun q => by
    have h4 : F (φ' (1, block r none)) = 0 := FM (q ⟨_, rfl⟩)
    rw [(h3' none).2, map_smul, smul_eq_mul] at h4
    exact Set.disjoint_left.1 hd ((Fz _).2 ((mul_eq_zero.1 h4).resolve_left (h3' none).1)) ⟨none, rfl⟩
  have lt : M < M ⊔ M' := lt_of_le_of_ne le_sup_left fun q => ne (by rw [q]; exact le_sup_right)
  have d3 := Submodule.finrank_lt_finrank_of_lt lt
  have d4 : finrank ℝ ↥(M ⊔ M') ≤ r + 2 := (Submodule.finrank_le _).trans (fE (r + 1)).le
  have d5 := Submodule.finrank_sup_add_finrank_inf_eq M M'
  have top : M ⊔ M' = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [fE]; omega)
  have pos : 0 < finrank ℝ ↥(M ⊓ M') := by omega
  obtain ⟨⟨z, hz⟩, z0⟩ := finrank_pos_iff_exists_ne_zero.1 pos
  have z1 : z ≠ 0 := fun q => z0 (Subtype.ext q)
  have cc : c = c' := by
    obtain ⟨⟨u, hu⟩, u', hu'⟩ := hz
    have e1 : g z = c • z := by rw [← hu]; exact h2 u
    have e2 : g z = c' • z := by rw [← hu']; exact h2' u'
    have : (c - c') • z = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right z1)
  refine ⟨c, fun z => ?_⟩
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨u', rfl⟩, rfl⟩ := Submodule.mem_sup.1 (by rw [top]; exact Submodule.mem_top : z ∈ M ⊔ M')
  rw [map_add, h2, h2', ← cc, smul_add]

end block

/-- Clause (iv): a linear map that keeps the line of each vector `(1, w_a)` is a multiple of the identity. So the identity is the only projective map that fixes each named vertex. -/
def NamesDetermine {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (w : Realization v) (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), (∀ a, g (1, w.1 a) = k a • (1, w.1 a)) → ∃ c : ℝ, ∀ z, g z = c • z

/-- **Theorem D with clause (iv).** -/
theorem theorem_D_names (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* O d) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (h11 : ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hr : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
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
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, h6⟩ := theorem_D (t + 1) hd G ρ hρ ν S hS hn hb (fun _ => h11) J'
    (by rintro h (j | ⟨p, b⟩) q
        · exact free h j (Sum.inl_injective q)
        · exact mul_eq_right.1 (congrArg Prod.fst (Sum.inr_injective q)))
    I' r' φ' (by rintro (j | p); exacts [hr j, Nat.lt_succ_self t]) (by rintro (j | p); exacts [hφ j, B]) F'
    (by rintro (j | p) i a
        · exact hF j i a
        · obtain ⟨c, hc⟩ := block_rational t i a
          refine ⟨MvPolynomial.C c, 1, fun y => ⟨by simp, ?_⟩⟩
          show block t i a = _
          rw [hc]; simp)
    (by rintro h (j | p); exacts [eI h j, rfl]) (by rintro h (j | p); exacts [er h j, rfl])
    (by rintro h (j | p) i a; exacts [eφ h j i a, rfl]) (by rintro h (j | p) y i a; exacts [eF h j y i a, rfl]) N
  refine ⟨V, fV, v, s, Θ, W, fun j => e (.inl j), h1, h2, h3, fun i j q => h4 _ _ fun q' => q (Sum.inl_injective q'), fun h j i => h5 h (.inl j) i, fun w j => h6 w (.inl j), fun w g k hg => ?_⟩
  exact two_blocks ht (h6 w (.inr (1, true))) (h6 w (.inr (1, false))) (h4 _ _ fun q => Bool.noConfusion (congrArg Prod.snd (Sum.inr_injective q))) g k hg

/-- **The projective symmetries of the polytopes `W(y)`.** If clause (iv) holds, each projective map that takes the vertices of `W(y)` to its vertices is an element `h` of `G` with `h y = y`. -/
theorem projective_symmetries {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) (y : S)
    (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (σ : Equiv.Perm V) (k : V → ℝ) (hg : ∀ a, 0 < k a ∧ g (1, (W y).1 a) = k a • (1, (W y).1 (σ a))) :
    ∃ (h : G) (c : ℝ), 0 < c ∧ h • y = y ∧ σ = s h ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, coordMap (ρ h) x) := by
  have hσ : σ ∈ Aut v := PT4.Cor.aut_of_proj (w := W y) (w' := W y) ⟨g, k, hg⟩
  obtain ⟨h, hh⟩ := s.surjective ⟨σ, hσ⟩
  have e : (s h : Equiv.Perm V) = σ := by rw [hh]
  have pi : Function.Injective (point (d := d)) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective
  have e3 : Θ (cls (W y)) = y := (congrArg Θ (H.inClass y)).trans (Θ.apply_symm_apply y)
  have hy : h • y = y := by
    obtain ⟨w', hw', -⟩ := exists_renamed (s h⁻¹) (W y)
    have h1 := H.equivariant h⁻¹ (W y) w' hw'
    have hw2 : ∀ a, w'.1 a = (W y).1 (σ a) := fun a => by
      rw [← e]
      have := hw' ((s h : Equiv.Perm V) a)
      rw [map_inv] at this
      simpa using this
    have h2 : cls (W y) = cls w' := Quot.sound ⟨g, k, fun a => ⟨(hg a).1, by rw [Equiv.refl_apply, hw2]; exact (hg a).2⟩⟩
    rw [← h2, e3] at h1
    exact (eq_inv_smul_iff.1 h1)
  have iso : ∀ a, coordMap (ρ h) ((W y).1 a) = (W y).1 (σ a) := fun a => pi (by
    rw [coordMap_point, H.isometry h y a, hy, e])
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ (ρ h⁻¹).toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  have L1 : ∀ x, L (coordMap (ρ h) x) = x := fun x => pi (by
    show (ρ h⁻¹ * ρ h) (point x) = point x
    rw [← map_mul, inv_mul_cancel, map_one]; rfl)
  have L2 : ∀ x, coordMap (ρ h) (L x) = x := fun x => pi (by
    show (ρ h * ρ h⁻¹) (point x) = point x
    rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  obtain ⟨c, hc⟩ := D (W y) ((LinearMap.prodMap LinearMap.id L) ∘ₗ g.toLinearMap) k fun a => by
    show (LinearMap.prodMap LinearMap.id L) (g (1, (W y).1 a)) = _
    rw [(hg a).2, map_smul, ← iso, LinearMap.prodMap_apply, L1]; rfl
  have hc2 : ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, coordMap (ρ h) x) := fun t x => by
    have h1 : ((g (t, x)).1, L (g (t, x)).2) = c • (t, x) := hc (t, x)
    have h2 := congrArg Prod.fst h1
    have h3 : L (g (t, x)).2 = c • x := congrArg Prod.snd h1
    refine Prod.ext h2 ?_
    show (g (t, x)).2 = c • coordMap (ρ h) x
    rw [← L2 (g (t, x)).2, h3]
    exact pi (by show ρ h (c • point x) = c • ρ h (point x); rw [map_smul])
  obtain ⟨a⟩ : Nonempty V := by
    by_contra q
    have := not_nonempty_iff.1 q
    have h1 := (W y).2.1.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
    exact absurd h1 (bot_ne_top)
  have ck : c = k a := by
    have := congrArg Prod.fst ((hc2 1 ((W y).1 a)).symm.trans (hg a).2)
    simpa using this
  exact ⟨h, c, ck ▸ (hg a).1, hy, e.symm, hc2⟩

end NamelessShapes.Reflections

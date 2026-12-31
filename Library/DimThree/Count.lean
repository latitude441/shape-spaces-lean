/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThreeFin.Main
public import Library.DimThree.Few

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
WORDS. `Few v`: there is a countable set C of realizations with the names of v such that each realization with these names is a projective image (with names) of a member of C.

(1) `dim_cover`: if the ranges of countably many C1 maps from a space of dimension p cover a neighbourhood in a space of dimension q, then q <= p (Hausdorff dimension: the range of each map has dimension <= p, a countable union has the supremum, a neighbourhood has dimension q).
(2) `dim_le_c`. Let N be the number of incident pairs, X the space of all (x, a) in R^(4 f0 + 4 f2), Psi the incidence equations. So each of them is a projective image of some c in C, that is, a value of the polynomial map Tc(M, s, t) = (s_i M (1, c_i), t_F b_F adj(M)), b_F the facet forms of c, on a space of dimension 16 + (f0 - 1) + f2. By (1), 4 f0 + 4 f2 - N <= dim K <= 15 + f0 + f2.
(3) `bound_c`.
(4) `three`.
(5) `simplicial`. Let each facet of a d-polytope have d vertices.

Notes on the statements. All definitions of polytopes, faces, isomorphisms and projective maps are those of PT4Fin. Everything is for ALL realizations. No cited theorem.

=== STATEMENTS
* dim_cover, Rz, Few, dim_le_c, bound_c, three, near_s, bound_s, simplicial : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the index i is the name of the vertex. A face is the set of the names of the vertices on which an affine form that is >= 0 on all vertices is 0. A facet is a face of dimension d - 1. "v is projectively equivalent to w by s", s a bijection of the names: a projective map defined on the whole first polytope (positive factors) carries each v_i to w_s(i); reflections are allowed. v is projectively unique if for EVERY d-polytope w and EVERY isomorphism s of the face lattice of v onto that of w, v is projectively equivalent to w by s. `Rz v w`: w is a polytope with the names and the faces of v. `Few v`: there is a countable set of realizations of v such that each realization of v is projectively equivalent, by the identity, to one of them.
* mem_range_c : a solution of the incidence equations whose points are a projective image of c is a value of the polynomial map of c
-/

/-! # Dim three: count

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Filter Topology

open scoped Matrix

set_option linter.unusedSectionVars false

namespace PT4.Dim3

open PT4Fin PT4.Pu3

/-! ## 1. Countably many C1 images of a smaller space cover no neighbourhood -/
theorem dim_cover {C P K : Type} [Countable C] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (Q : C → P → K) (hQ : ∀ c, ContDiff ℝ 1 (Q c)) {x : K} (h : (⋃ c, Set.range (Q c)) ∈ 𝓝 x) : finrank ℝ K ≤ finrank ℝ P := by
  have h1 := Real.dimH_of_mem_nhds h
  rw [dimH_iUnion] at h1
  have h2 : ((finrank ℝ K : ℕ) : ENNReal) ≤ (finrank ℝ P : ℕ) := by
    rw [← h1]; exact iSup_le fun c => ((hQ c).differentiable one_ne_zero).dimH_range_le
  exact_mod_cast h2

/-- the realizations of the face lattice of v with the same names -/
def Rz {ι : Type} {d : ℕ} (v w : ι → Fin d → ℝ) : Prop := IsPolytope w ∧ IsCombIso v w (Equiv.refl ι)

/-- countably many realizations meet every projective class -/
def Few {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ C : Set (ι → Fin d → ℝ), C.Countable ∧ (∀ c ∈ C, Rz v c) ∧ ∀ w, Rz v w → ∃ c ∈ C, IsProjIso c w (Equiv.refl ι)

section three

variable {ι : Type} [Fintype ι] {v : ι → Fin 3 → ℝ}

open Classical in
/-- the images of the polytope c under the linear maps, with factors -/
noncomputable def Tc (c : ι → Fin 3 → ℝ) (a : Fct v → R4) (i₀ : ι) (q : Param v i₀) : X v :=
  (fun i => (if h : i ≠ i₀ then q.2.1 ⟨i, h⟩ else 1) • (Matrix.of q.1 *ᵥ co (hom c i)), fun F => q.2.2 F • (a F ᵥ* (Matrix.of q.1).adjugate))

theorem Tc_contDiff (c : ι → Fin 3 → ℝ) (a : Fct v → R4) (i₀ : ι) : ContDiff ℝ 1 (Tc (v := v) c a i₀) := by
  have h0 : ∀ i j, ContDiff ℝ 1 fun q : Param v i₀ => Matrix.of q.1 i j := fun i j => by
    show ContDiff ℝ 1 fun q : Param v i₀ => q.1 i j
    fun_prop
  refine ContDiff.prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_) (contDiff_pi.2 fun F => contDiff_pi.2 fun k => ?_)
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine ContDiff.mul ?_ (ContDiff.sum fun j _ => (h0 k j).mul contDiff_const)
    by_cases h : i ≠ i₀
    · simp only [dite_eq_left h]; fun_prop
    · simp only [dite_eq_right h]; exact contDiff_const
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    refine ContDiff.mul (by fun_prop) (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_adj _ h0 j k))

/-- a solution of the incidence equations whose points are a projective image of c is a value of the polynomial map of c -/
theorem mem_range_c (c : ι → Fin 3 → ℝ) (a : Fct v → R4) (hr : ∀ F : Fct v, finrank ℝ (Submodule.span ℝ (hom c '' F.1)) = 3) (h0 : ∀ F, a F ≠ 0) (hz : ∀ F : Fct v, ∀ i ∈ F.1, fm (a F) (hom c i) = 0)
    (i₀ : ι) (t : Tm v) (hp : IsProjIso c (aff t) (Equiv.refl ι)) : t.1 ∈ Set.range (Tc (v := v) c a i₀) := by
  classical
  obtain ⟨g, k, hg⟩ := hp
  let c' : ι → ℝ := fun i => t.1.1 i 0 / k i
  have hc : ∀ i, 0 < c' i := fun i => div_pos (t.2.2 i) (hg i).1
  have hx : ∀ i, t.1.1 i = c' i • co (g (hom c i)) := fun i => by
    have h3 : g (hom c i) = k i • ((1, aff t i) : Eh 3) := (hg i).2
    rw [h3, map_smul, aff_hom, smul_smul, smul_smul]
    have h4 := (hg i).1.ne'
    have h5 := (t.2.2 i).ne'
    have : c' i * (k i * (t.1.1 i 0)⁻¹) = 1 := by simp only [c']; field_simp
    rw [← mul_assoc] at this
    rw [mul_assoc, ← mul_assoc, this, one_smul]
  let f : R4 ≃ₗ[ℝ] R4 := co.symm.trans (g.trans co)
  let M : Matrix (Fin 4) (Fin 4) ℝ := c' i₀ • LinearMap.toMatrix' f.toLinearMap
  let M' : Matrix (Fin 4) (Fin 4) ℝ := (c' i₀)⁻¹ • LinearMap.toMatrix' f.symm.toLinearMap
  have hM : ∀ z, M *ᵥ co z = c' i₀ • co (g z) := fun z => by
    simp only [M]
    rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec]
    show c' i₀ • co (g (co.symm (co z))) = _
    rw [co.symm_apply_apply]
  have hMM : M * M' = 1 := by
    simp only [M, M']
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hc i₀).ne', one_smul, ← LinearMap.toMatrix'_comp,
      show f.toLinearMap ∘ₗ f.symm.toLinearMap = LinearMap.id from LinearMap.ext fun z => f.apply_symm_apply z, LinearMap.toMatrix'_id]
  have hdet : M.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hMM
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hform : ∀ F : Fct v, ∃ e : ℝ, t.1.2 F ᵥ* M = e • a F := fun F => by
    obtain ⟨e, he⟩ := form_unique _ (hr F) (fm (a F)) (fm (t.1.2 F ᵥ* M)) (fun h => h0 F (fm.injective (by rw [h, map_zero]))) (zero_on_span c F.1 _ (hz F)) (zero_on_span c F.1 _ fun i hi => by
      rw [fm_apply, ← Matrix.dotProduct_mulVec]
      show t.1.2 F ⬝ᵥ (M *ᵥ co (hom c i)) = 0
      have h3 : t.1.2 F ⬝ᵥ t.1.1 i = 0 := congrFun t.2.1 ⟨(i, F), hi⟩
      rw [hx, dotProduct_smul, smul_eq_mul] at h3
      rw [hM, dotProduct_smul, (mul_eq_zero.1 h3).resolve_left (hc i).ne', smul_zero])
    exact ⟨e, fm.injective (by rw [he, map_smul])⟩
  choose e he using hform
  refine ⟨(M, fun i => c' i.1 / c' i₀, fun F => e F / M.det), ?_⟩
  apply Prod.ext
  · funext i
    show (if h : i ≠ i₀ then c' i / c' i₀ else 1) • (M *ᵥ co (hom c i)) = t.1.1 i
    rw [hM, hx i, smul_smul]
    congr 1
    by_cases h : i ≠ i₀
    · rw [dite_eq_left h, div_mul_cancel₀ _ (hc i₀).ne']
    · rw [dite_eq_right h, one_mul, not_not.1 h]
  · funext F
    show (e F / M.det) • (a F ᵥ* M.adjugate) = t.1.2 F
    have h3 : (t.1.2 F ᵥ* M) ᵥ* M.adjugate = M.det • t.1.2 F := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
    rw [he, Matrix.smul_vecMul] at h3
    rw [div_eq_inv_mul, mul_smul, h3, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- the dimension count for countably many classes -/
theorem dim_le_c (hv : IsPolytope v) (hU : Few v) : 4 * Fintype.card ι + 4 * Fintype.card (Fct v) ≤ Fintype.card (Pr v) + (15 + Fintype.card ι + Fintype.card (Fct v)) := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨h, H'⟩ := exists_forms v
  obtain ⟨a, ha⟩ : ∃ a : Fct v → R4, (fun F => fm (a F)) = h := ⟨fun F => fm.symm (h F), by funext F; exact fm.apply_symm_apply _⟩
  have H : Forms v fun F => fm (a F) := by rw [ha]; exact H'
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := finrank_Eh 3
    rw [← finrank_top, ← hs, finrank_bot] at this
    omega
  obtain ⟨i₀⟩ := hι
  obtain ⟨C, hCc, hCr, hCw⟩ := hU
  have : Countable C := hCc.to_subtype
  have hac : ∀ c : C, ∃ b : Fct v → R4, ∀ F : Fct v, b F ≠ 0 ∧ ∀ i ∈ F.1, fm (b F) (hom c.1 i) = 0 := fun c => by
    obtain ⟨r, R⟩ := exists_forms c.1
    have hsc := span_of_affine c.1 (hCr c.1 c.2).1.1
    refine ⟨fun F => fm.symm (r ⟨F.1, (fct_same hv (hCr c.1 c.2).1 (hCr c.1 c.2).2 F.1).1 F.2⟩), fun F => ⟨fun h0 => R.ne hsc _ ((LinearEquiv.map_eq_zero_iff _).1 h0), fun i hi => ?_⟩⟩
    rw [fm.apply_symm_apply]
    exact (R.zr _ i).2 hi
  let bb : C → Fct v → R4 := fun c => Classical.choose (hac c)
  have hbb : ∀ c F, bb c F ≠ 0 ∧ ∀ i ∈ F.1, fm (bb c F) (hom c.1 i) = 0 := fun c F => Classical.choose_spec (hac c) F
  let D := Dp (base v a)
  let K : Submodule ℝ (X v) := LinearMap.ker D.toLinearMap
  obtain ⟨p0, hp0⟩ := K.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 K.injective_subtype)
  let p : X v →L[ℝ] K := LinearMap.toContinuousLinearMap p0
  have hp : ∀ z : K, p z.1 = z := fun z => LinearMap.congr_fun hp0 z
  let G : X v → (Pr v → ℝ) × K := fun y => (Psi y, p (y - base v a))
  have hG : HasStrictFDerivAt G (D.prod p) (base v a) := by
    refine (hasDeriv_Psi _).prodMk ?_
    have := p.hasStrictFDerivAt.comp (base v a) ((hasStrictFDerivAt_id (𝕜 := ℝ) (base v a)).sub_const (base v a))
    exact this
  have hGs : LinearMap.range (D.prod p).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨r, n⟩
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 (jac_surj hv a H) r
    have hy : D y = r := hy
    refine ⟨y - (p y).1 + n.1, ?_⟩
    have h1 : D (p y).1 = 0 := (p y).2
    have h2 : D n.1 = 0 := n.2
    refine Prod.ext ?_ ?_
    · show D (y - (p y).1 + n.1) = r
      rw [map_add, map_sub, h1, h2, hy, sub_zero, add_zero]
    · show p (y - (p y).1 + n.1) = n
      rw [map_add, map_sub, hp, hp, sub_self, zero_add]
  have hmap := hG.map_nhds_eq_of_surj hGs
  have hG0 : G (base v a) = (0, 0) := by
    simp only [G]; rw [(base_mem a H).1, sub_self, map_zero]
  have hnear : ∀ᶠ y in 𝓝 (base v a), Psi y = 0 → ∃ c : C, y ∈ Set.range (Tc (v := v) c.1 (bb c) i₀) := by
    have h1 := near hv a H
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    have h2 : ∀ᶠ y in 𝓝 (base v a), ∀ i, 0 < y.1 i 0 := by
      rw [eventually_all]
      intro i
      have hc : Continuous fun y : X v => y.1 i 0 := by fun_prop
      exact hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds ((base_mem a H).2 i))
    filter_upwards [h1, h2] with y h3 h4 h5
    obtain ⟨c, hc, hpc⟩ := hCw _ (h3 ⟨y, h5, h4⟩ rfl)
    exact ⟨⟨c, hc⟩, mem_range_c c _ (fun F => ((fct_same hv (hCr c hc).1 (hCr c hc).2 F.1).1 F.2).2) (fun F => (hbb ⟨c, hc⟩ F).1) (fun F => (hbb ⟨c, hc⟩ F).2) i₀ ⟨y, h5, h4⟩ hpc⟩
  let Q : C → Param v i₀ → K := fun c q => p (Tc (v := v) c.1 (bb c) i₀ q - base v a)
  have hQ : (⋃ c, Set.range (Q c)) ∈ 𝓝 (0 : K) := by
    have h1 : G '' {y | Psi y = 0 → ∃ c : C, y ∈ Set.range (Tc (v := v) c.1 (bb c) i₀)} ∈ 𝓝 ((0, 0) : (Pr v → ℝ) × K) := by
      rw [← hG0, ← hmap]; exact image_mem_map hnear
    have h2 : Continuous fun n : K => ((0, n) : (Pr v → ℝ) × K) := by fun_prop
    refine mem_of_superset (h2.continuousAt.preimage_mem_nhds h1) ?_
    rintro n ⟨y, hy, hyn⟩
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hyn
    obtain ⟨c, q, rfl⟩ := hy h3
    exact Set.mem_iUnion.2 ⟨c, q, h4⟩
  have hle : finrank ℝ K ≤ finrank ℝ (Param v i₀) :=
    dim_cover Q (fun c => p.contDiff.comp ((Tc_contDiff c.1 (bb c) i₀).sub contDiff_const)) hQ
  have e0 : ∀ (κ : Type) [Fintype κ], finrank ℝ (κ → R4) = 4 * Fintype.card κ := fun κ _ => by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  have e1 : finrank ℝ (Param v i₀) = 16 + ((Fintype.card ι - 1) + Fintype.card (Fct v)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, e0, Fintype.card_fin]
    congr 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have e2 : finrank ℝ (X v) = 4 * Fintype.card ι + 4 * Fintype.card (Fct v) := by
    rw [Module.finrank_prod, e0, e0]
  have e3 := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have e4 : finrank ℝ (LinearMap.range D.toLinearMap) = Fintype.card (Pr v) := by
    rw [jac_surj hv a H, finrank_top, Module.finrank_fintype_fun_eq_card]
  have e5 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  rw [e4, e2] at e3
  have e6 : finrank ℝ K = finrank ℝ (LinearMap.ker D.toLinearMap) := rfl
  omega

/-- a 3-polytope with countably many classes has f0 + f2 <= 11 -/
theorem bound_c (hv : IsPolytope v) (hU : Few v) : Fintype.card ι + Nat.card (Fct v) ≤ 11 := by
  classical
  have h1 := dim_le_c hv hU
  have h2 := total_le hv (Finset.univ : Finset (Fct v))
  have h3 : inc (Finset.univ : Finset ι) (Finset.univ : Finset (Fct v)) = Fintype.card (Pr v) := by
    rw [Fintype.card_subtype]
    unfold inc
    rw [Finset.univ_product_univ]
  rw [h3, Finset.card_univ] at h2
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Dimension 3: countably many projective classes give one class.** -/
theorem three (hv : IsPolytope v) (hU : Few v) : ProjectivelyUnique v := by
  have h := bound_c hv hU
  by_cases h5 : Fintype.card ι ≤ 5
  · exact few_vertices v hv h5
  · exact few_facets v hv (by omega)

end three

section simplicial

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- homogeneous coordinates -/
def tw (d : ℕ) : Eh d ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := Fin.consLinearEquiv ℝ (fun _ : Fin (d + 1) => ℝ)

theorem tw_zero (z : Eh d) : tw d z 0 = z.1 := rfl

theorem tw_succ (z : Eh d) (k : Fin d) : tw d z k.succ = z.2 k := rfl

/-- the determinant form of d points -/
noncomputable def dt (r : Fin d → Fin (d + 1) → ℝ) : Dual ℝ (Eh d) :=
  ((Matrix.detRowAlternating (n := Fin (d + 1)) (R := ℝ)).toMultilinearMap.toLinearMap (Fin.cons 0 r) 0) ∘ₗ (tw d).toLinearMap

theorem dt_apply (r : Fin d → Fin (d + 1) → ℝ) (z : Eh d) : dt r z = Matrix.det (Matrix.of (Fin.cons (tw d z) r : Fin (d + 1) → Fin (d + 1) → ℝ)) := by
  show Matrix.det (Function.update (Fin.cons 0 r : Fin (d + 1) → Fin (d + 1) → ℝ) 0 (tw d z)) = _
  rw [Fin.update_cons_zero]; rfl

theorem dt_zero (r : Fin d → Fin (d + 1) → ℝ) (z : Eh d) (k : Fin d) (s : ℝ) (h : tw d z = s • r k) : dt r z = 0 := by
  have h1 : z = s • (tw d).symm (r k) := by rw [← map_smul, ← h, LinearEquiv.symm_apply_apply]
  rw [h1, map_smul, dt_apply, LinearEquiv.apply_symm_apply, Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm (by funext j; simp), smul_zero]

/-- the points with positive first coordinate -/
abbrev Ts (ι : Type) (d : ℕ) : Type := {y : ι → Fin (d + 1) → ℝ // ∀ i, 0 < y i 0}

noncomputable def af (t : Ts ι d) (i : ι) (k : Fin d) : ℝ := t.1 i k.succ / t.1 i 0

theorem af_hom (t : Ts ι d) (i : ι) : tw d (1, af t i) = (t.1 i 0)⁻¹ • t.1 i := by
  have h := (t.2 i).ne'
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [tw_zero, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h]
  · rw [tw_succ, Pi.smul_apply, smul_eq_mul]; exact div_eq_inv_mul _ _

theorem af_cont : Continuous (af (ι := ι) (d := d)) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  have h1 : ∀ k : Fin (d + 1), Continuous fun t : Ts ι d => t.1 i k := fun k => (continuous_apply k).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (h1 _).div (h1 _) fun t => (t.2 i).ne'

/-- the vertices themselves -/
def bs (v : ι → Fin d → ℝ) : Ts ι d := ⟨fun i => tw d (hom v i), fun i => by show 0 < tw d (hom v i) 0; rw [tw_zero]; exact one_pos⟩

theorem af_bs (v : ι → Fin d → ℝ) : af (bs v) = v := by
  funext i k
  show tw d (hom v i) k.succ / tw d (hom v i) 0 = v i k
  rw [tw_succ, tw_zero]; exact div_one _

/-- all points near the vertices of a simplicial polytope are the vertices of a polytope with the same labelled face lattice -/
theorem near_s (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hS : ∀ F : Fct v, F.1.ncard = d) : ∀ᶠ t in 𝓝 (bs v), Rz v (af t) := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨h, H⟩ := exists_forms v
  have he : ∀ F : Fct v, Nonempty (Fin d ≃ F.1) := fun F => ⟨(Finite.equivFinOfCardEq (show Nat.card F.1 = d from hS F)).symm⟩
  let e : ∀ F : Fct v, Fin d ≃ F.1 := fun F => (he F).some
  have hz : ∀ (F : Fct v) (t : Ts ι d), ∀ j ∈ F.1, dt (fun k => t.1 (e F k).1) (1, af t j) = 0 := fun F t j hj =>
    dt_zero _ _ ((e F).symm ⟨j, hj⟩) (t.1 j 0)⁻¹ (by rw [af_hom, Equiv.apply_symm_apply])
  have hne : ∀ F : Fct v, dt (fun k => (bs v).1 (e F k).1) ≠ 0 := fun F h0 => by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ F.1 := by
      by_contra hc; push Not at hc
      exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
    have hr : Set.range (fun k => hom v (e F k).1) = hom v '' F.1 := by
      ext y; constructor
      · rintro ⟨k, rfl⟩; exact ⟨_, (e F k).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨(e F).symm ⟨i, hi⟩, by simp⟩
    have li : LinearIndependent ℝ fun k => hom v (e F k).1 := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hr, F.2.2, Fintype.card_fin]
    have li2 : LinearIndependent ℝ (Fin.cons (hom v j) (fun k => hom v (e F k).1) : Fin (d + 1) → Eh d) := by
      refine li.finCons fun hm => hj ?_
      rw [hr] at hm
      exact (H.zr F j).1 (zero_on_span v F.1 (h F) (fun i hi => (H.zr F i).2 hi) _ hm)
    have li3 := li2.map' (tw d).toLinearMap (tw d).ker
    have e3 : (tw d).toLinearMap ∘ (Fin.cons (hom v j) (fun k => hom v (e F k).1) : Fin (d + 1) → Eh d) = Fin.cons (tw d (hom v j)) (fun k => (bs v).1 (e F k).1) := by
      funext k; refine Fin.cases ?_ (fun k => ?_) k <;> rfl
    rw [e3] at li3
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 (show LinearIndependent ℝ (Matrix.of (Fin.cons (tw d (hom v j)) (fun k => (bs v).1 (e F k).1) : Fin (d + 1) → Fin (d + 1) → ℝ)).row from li3))
    rw [← dt_apply, h0] at hd
    exact not_isUnit_zero hd
  have hs' : ∀ F : Fct v, ∃ s : ℝ, h F = s • dt (fun k => (bs v).1 (e F k).1) := fun F =>
    form_unique _ F.2.2 _ (h F) (hne F) (zero_on_span v F.1 _ fun i hi => by have := hz F (bs v) i hi; rwa [af_bs] at this) (zero_on_span v F.1 _ fun i hi => (H.zr F i).2 hi)
  choose s hs2 using hs'
  refine same_faces (bs v) v hv af af_cont (af_bs v) (fun F t => s F • dt (fun k => t.1 (e F k).1)) (fun F => ?_) ?_ fun F t j hj => ?_
  · simp only [LinearMap.smul_apply, dt_apply]
    refine continuous_const.mul (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact continuous_const
      · show Continuous fun p : Ts ι d × (Fin d → ℝ) => p.2 j
        fun_prop
    · show Continuous fun p : Ts ι d × (Fin d → ℝ) => p.1.1 (e F i).1 j
      exact (continuous_apply j).comp ((continuous_apply (e F i).1).comp (continuous_subtype_val.comp continuous_fst))
  · have : (fun F => s F • dt (fun k => (bs v).1 (e F k).1)) = h := by funext F; exact (hs2 F).symm
    rw [this]; exact H
  · rw [LinearMap.smul_apply, hz F t j hj, smul_zero]

open Classical in
/-- the images of c under the linear maps, with factors -/
noncomputable def Ps (c : ι → Fin d → ℝ) (i₀ : ι) (q : (Fin (d + 1) → Fin (d + 1) → ℝ) × ({i : ι // i ≠ i₀} → ℝ)) : ι → Fin (d + 1) → ℝ :=
  fun i => (if h : i ≠ i₀ then q.2 ⟨i, h⟩ else 1) • (Matrix.of q.1 *ᵥ tw d (hom c i))

theorem Ps_contDiff (c : ι → Fin d → ℝ) (i₀ : ι) : ContDiff ℝ 1 (Ps c i₀) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
  simp only [Ps, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine ContDiff.mul ?_ (ContDiff.sum fun j _ => ContDiff.mul ?_ contDiff_const)
  · by_cases h : i ≠ i₀
    · simp only [dite_eq_left h]; fun_prop
    · simp only [dite_eq_right h]; exact contDiff_const
  · show ContDiff ℝ 1 fun q : (Fin (d + 1) → Fin (d + 1) → ℝ) × ({i : ι // i ≠ i₀} → ℝ) => q.1 k j
    fun_prop

theorem mem_range_s (c : ι → Fin d → ℝ) (i₀ : ι) (t : Ts ι d) (hp : IsProjIso c (af t) (Equiv.refl ι)) : t.1 ∈ Set.range (Ps c i₀) := by
  classical
  obtain ⟨g, k, hg⟩ := hp
  let c' : ι → ℝ := fun i => t.1 i 0 / k i
  have hc : ∀ i, 0 < c' i := fun i => div_pos (t.2 i) (hg i).1
  have hx : ∀ i, t.1 i = c' i • tw d (g (hom c i)) := fun i => by
    have h3 : g (hom c i) = k i • ((1, af t i) : Eh d) := (hg i).2
    rw [h3, map_smul, af_hom, smul_smul, smul_smul]
    have h4 := (hg i).1.ne'
    have h5 := (t.2 i).ne'
    have : c' i * (k i * (t.1 i 0)⁻¹) = 1 := by simp only [c']; field_simp
    rw [← mul_assoc] at this
    rw [mul_assoc, ← mul_assoc, this, one_smul]
  let f : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := ((tw d).symm.trans (g.trans (tw d))).toLinearMap
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := c' i₀ • LinearMap.toMatrix' f
  have hM : ∀ z, M *ᵥ tw d z = c' i₀ • tw d (g z) := fun z => by
    simp only [M]
    rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec]
    show c' i₀ • tw d (g ((tw d).symm (tw d z))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨(M, fun i => c' i.1 / c' i₀), ?_⟩
  funext i
  show (if h : i ≠ i₀ then c' i / c' i₀ else 1) • (M *ᵥ tw d (hom c i)) = t.1 i
  rw [hM, hx i, smul_smul]
  congr 1
  by_cases h : i ≠ i₀
  · rw [dite_eq_left h, div_mul_cancel₀ _ (hc i₀).ne']
  · rw [dite_eq_right h, one_mul, not_not.1 h]

/-- a simplicial d-polytope with countably many classes has at most d + 2 vertices -/
theorem bound_s (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hS : ∀ F : Fct v, F.1.ncard = d) (hU : Few v) : Fintype.card ι ≤ d + 2 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton ι := ⟨fun i j => hv.2.injective (Subsingleton.elim _ _)⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    omega
  by_cases hι : Nonempty ι
  swap
  · rw [not_nonempty_iff] at hι; rw [Fintype.card_eq_zero]; omega
  obtain ⟨i₀⟩ := hι
  obtain ⟨C, hCc, -, hCw⟩ := hU
  have : Countable C := hCc.to_subtype
  have hQ : (⋃ c : C, Set.range (Ps c.1 i₀)) ∈ 𝓝 (bs v).1 := by
    have h1 := near_s v hv hS
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    have h2 : ∀ᶠ y in 𝓝 (bs v).1, ∀ i, 0 < y i 0 := by
      rw [eventually_all]
      intro i
      have hc : Continuous fun y : ι → Fin (d + 1) → ℝ => y i 0 := by fun_prop
      exact hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds ((bs v).2 i))
    filter_upwards [h1, h2] with y h3 h4
    obtain ⟨c, hc, hpc⟩ := hCw _ (h3 ⟨y, h4⟩ rfl)
    exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, mem_range_s c i₀ ⟨y, h4⟩ hpc⟩
  have hle := dim_cover (fun c : C => Ps c.1 i₀) (fun c => Ps_contDiff c.1 i₀) hQ
  have e0 : ∀ (κ : Type) [Fintype κ], finrank ℝ (κ → Fin (d + 1) → ℝ) = (d + 1) * Fintype.card κ := fun κ _ => by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, e0, e0, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hle
  have e5 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  by_contra hlt
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = d + 3 + m := ⟨Fintype.card ι - (d + 3), by omega⟩
  rw [hm] at hle
  have : (d + 1) * (d + 3 + m) ≤ (d + 1) * (d + 1) + (d + 2 + m) := by omega
  nlinarith

/-- **Simplicial polytopes: countably many projective classes give one class.** -/
theorem simplicial (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hS : ∀ F : Fct v, F.1.ncard = d) (hU : Few v) : ProjectivelyUnique v :=
  few_vertices v hv (bound_s v hv hS hU)

end simplicial

end PT4.Dim3

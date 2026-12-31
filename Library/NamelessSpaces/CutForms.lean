/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedSym.Main
public import Library.Polar.Gen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the facet forms of Section 3.2 and their rule under the group. Written from the Lean proof.

For a list c = (a; b_1, .., b_(d-1)) of names let delta_c(x) be the determinant of the vectors X_(b_i) - X_a and x - X_a, written as a linear form on R x R^d. For a facet F let H_F(x) be the sum over the names k outside F and over all lists c of d names in F of delta_c(x) delta_c(X_k).
HF_form. The points of F lie in a hyperplane, and delta_c is 0 at each of them for each list c in F. So H_F is 0 on F. If c spans the hyperplane, delta_c is a non-zero multiple of the form f >= 0 of the facet. If c does not span it, delta_c = 0. So each product delta_c(x) delta_c(X_k) is a non-negative multiple of f(x) f(X_k), and some list spans the hyperplane. So H_F is positive at each vertex outside F.
ker_face. The facets that contain a face K have forms whose common kernel is the span of K, because a face is the intersection of the facets that contain it.
dual_vec. At a simple vertex the d forms are independent modulo the vector of the vertex. So there is a vector at which one of them is 1 and the others are 0.
HF_iso. Let M be a matrix with det(M)^2 = 1 that takes the vertices X_a to X'_(s(a)). Then delta_c for X' at Mx is det(M) times delta_c for X at x. In H_F two such factors occur, so the sign goes out.

=== STATEMENTS
* HF_form : For a polytope x and a facet Z the form H_Z is 0 at the vertices in Z and positive at all other vertices.
* HF_nonneg : For a polytope x and a facet Z the form H_Z is >= 0 at all vertices.
* HF_iso : If a matrix M with det(M)^2 = 1 takes the vertex a of x to the vertex s(a) of x', for a permutation s of the names, then the form of s(Z) for x' at the image of z is the form of Z for x at z.
* ker_face : A vector at which the forms of all facets through a face K are 0 is in the linear span of the vertex vectors of K.
* dual_vec : If a vertex of a polytope in R^d is on exactly d facets, then for each of these facets there is a vector at which its form is 1 and the forms of the others are 0.
-/

/-! # Nameless spaces: cut forms

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2

open Module Matrix

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet isFacet_iff form_unique zero_on_span finrank_Eh span_of_affine face_vertex face_iff Fct)

open scoped Classical

variable {m : ℕ} {V : Type}

/-- the form `x ↦ ⟨u, x⟩` -/
def dt {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := u ⬝ᵥ x
  map_add' := dotProduct_add u
  map_smul' c x := dotProduct_smul c u x

/-- `δ_c(x) = det(X_{b_1} - X_a, ..., X_{b_{d-1}} - X_a, x - X_a)` for the list `c = (a; b_1, ..., b_{d-1})`, as a form on `E = ℝ × ℝ^d` -/
noncomputable def dl (x : V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → V) : Dual ℝ (Eh (m + 1)) :=
  ((Matrix.detRowAlternating (n := Fin (m + 1)) (R := ℝ)).toMultilinearMap.toLinearMap (Fin.snoc (fun i : Fin m => x (c i.succ) - x (c 0)) 0) (Fin.last m)) ∘ₗ
    (LinearMap.snd ℝ ℝ (Fin (m + 1) → ℝ) - (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)).smulRight (x (c 0)))

/-- the matrix with the rows `X_{b_i} - X_a` and `u` -/
def Mt (x : V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → V) (u : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (m + 1) → ℝ) (fun i : Fin m => x (c i.succ) - x (c 0)) u)

theorem Mt_last (x : V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → V) (u : Fin (m + 1) → ℝ) : Mt x c u (Fin.last m) = u := by
  show (Fin.snoc (α := fun _ => Fin (m + 1) → ℝ) (fun i : Fin m => x (c i.succ) - x (c 0)) u) (Fin.last m) = u
  rw [Fin.snoc_last]

theorem Mt_cs (x : V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → V) (u : Fin (m + 1) → ℝ) (i : Fin m) : Mt x c u i.castSucc = x (c i.succ) - x (c 0) := by
  show (Fin.snoc (α := fun _ => Fin (m + 1) → ℝ) (fun i : Fin m => x (c i.succ) - x (c 0)) u) i.castSucc = _
  rw [Fin.snoc_castSucc]

theorem dl_apply (x : V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → V) (z : Eh (m + 1)) : dl x c z = (Mt x c (z.2 - z.1 • x (c 0))).det := by
  unfold dl Mt
  rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, Fin.update_snoc_last]
  rfl

/-- the printed formula: `H_F[y](x) = Σ_{k ∉ F} Σ_c δ_c(x) δ_c(X_k)`, `c` over all lists of `d` names in `F` -/
noncomputable def HF [Fintype V] (x : V → Fin (m + 1) → ℝ) (Z : Set V) : Dual ℝ (Eh (m + 1)) :=
  ∑ k : V, if k ∈ Z then 0 else ∑ c : Fin (m + 1) → V, if ∀ i, c i ∈ Z then dl x c (hom x k) • dl x c else 0

section

variable [Fintype V] {x : V → Fin (m + 1) → ℝ}

theorem dl_zero {Z : Set V} {f : Dual ℝ (Eh (m + 1))} (f0 : ∀ i ∈ Z, f (hom x i) = 0) (fn : f ≠ 0) {c : Fin (m + 1) → V} (hc : ∀ i, c i ∈ Z) {b : V} (hb : b ∈ Z) :
    dl x c (hom x b) = 0 := by
  rw [dl_apply]
  by_contra h
  set M := Mt x c ((hom x b).2 - (hom x b).1 • x (c 0)) with hM
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (Ne.isUnit h)
  have df : ∀ a ∈ Z, f (0, x a - x (c 0)) = 0 := fun a ha => by
    have : ((0, x a - x (c 0)) : Eh (m + 1)) = hom x a - hom x (c 0) := by ext <;> simp [hom]
    rw [this, map_sub, f0 a ha, f0 _ (hc 0), sub_zero]
  let u : Fin (m + 1) → ℝ := fun i => f (0, Pi.single i 1)
  have fu : ∀ w, f (0, w) = w ⬝ᵥ u := fun w => by
    have : ((0, w) : Eh (m + 1)) = ∑ i, w i • ((0, Pi.single i 1) : Eh (m + 1)) := by
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have Mu : M *ᵥ u = 0 := by
    funext i
    show M i ⬝ᵥ u = 0
    rw [← fu]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : M (Fin.last m) = x b - x (c 0) := by rw [hM, Mt_last]; simp [hom]
      rw [this]; exact df b hb
    · have : M j.castSucc = x (c j.succ) - x (c 0) := by rw [hM, Mt_cs]
      rw [this]; exact df _ (hc _)
  have u0 : u = 0 := Matrix.mulVec_injective_of_isUnit hu (by rw [Mu, Matrix.mulVec_zero])
  refine fn (LinearMap.ext fun z => ?_)
  have h1 : f (0, z.2 - z.1 • x (c 0)) = 0 := by rw [fu, u0, dotProduct_zero]
  have h2 : z = z.1 • hom x (c 0) + (0, z.2 - z.1 • x (c 0)) := by ext <;> simp [hom]
  rw [h2, map_add, h1, map_smul, f0 _ (hc 0), smul_zero, add_zero]; rfl

theorem HF_form (hx : IsPolytope x) {Z : Set V} (hZ : IsFacet x Z) : (∀ i ∈ Z, HF x Z (hom x i) = 0) ∧ ∀ i, i ∉ Z → 0 < HF x Z (hom x i) := by
  obtain ⟨hf, rZ⟩ := (isFacet_iff x hx Z).1 hZ
  obtain ⟨f, f0, f1⟩ := (PT4.GConv.isFace_vf x Z).1 hf
  obtain ⟨k0, hk0⟩ : ∃ k, k ∉ Z := by by_contra q; push Not at q; exact hZ.2.1 (Set.eq_univ_of_forall q)
  have fn : f ≠ 0 := fun q => by have := f1 k0 hk0; rw [q] at this; exact lt_irrefl _ this
  have uq : ∀ g : Dual ℝ (Eh (m + 1)), (∀ i ∈ Z, g (hom x i) = 0) → ∃ t : ℝ, g = t • f := fun g hg =>
    form_unique (Submodule.span ℝ (hom x '' Z)) rZ f g fn (zero_on_span x Z f f0) (zero_on_span x Z g hg)
  have ml : ∀ c : Fin (m + 1) → V, (∀ i, c i ∈ Z) → ∃ t : ℝ, dl x c = t • f := fun c hc => uq _ fun b hb => dl_zero f0 fn hc hb
  -- a list with a non-zero form
  have ne : Z.Nonempty := by
    by_contra q
    rw [Set.not_nonempty_iff_eq_empty] at q
    rw [q, Set.image_empty, Submodule.span_empty, finrank_bot] at rZ; omega
  obtain ⟨a, ha⟩ := ne
  have rv : finrank ℝ (vectorSpan ℝ (x '' Z)) = m := by have := PT4.Sm2.rank_vs x Z ⟨a, ha⟩; omega
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem x ha)] at rv
  obtain ⟨g, hg, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun p => p -ᵥ x a) '' (x '' Z))
  let e := finCongr rv
  have hg' : ∀ i : Fin m, ∃ b ∈ Z, x b - x a = g (e.symm i) := fun i => by
    obtain ⟨-, ⟨b, hb, rfl⟩, h⟩ := hg (e.symm i); exact ⟨b, hb, h⟩
  choose b hb1 hb2 using hg'
  let c : Fin (m + 1) → V := Fin.cons a b
  have hc : ∀ i, c i ∈ Z := fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [ha, hb1 j]
  have c0 : dl x c (hom x k0) ≠ 0 := by
    rw [dl_apply]
    intro h
    obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have r1 : ∀ i : Fin m, (x (b i) - x a) ⬝ᵥ u = 0 := fun i => by
      have : Mt x c _ i.castSucc ⬝ᵥ u = 0 := congrFun hu i.castSucc
      rwa [Mt_cs] at this
    have r2 : (x k0 - x a) ⬝ᵥ u = 0 := by
      have : Mt x c _ (Fin.last m) ⬝ᵥ u = 0 := congrFun hu (Fin.last m)
      rw [Mt_last] at this
      have e : (hom x k0).2 - (hom x k0).1 • x (c 0) = x k0 - x a := by show x k0 - (1 : ℝ) • x a = _; rw [one_smul]
      rwa [e] at this
    let φ : Dual ℝ (Eh (m + 1)) := dt u ∘ₗ (LinearMap.snd ℝ ℝ (Fin (m + 1) → ℝ) - (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)).smulRight (x a))
    have φv : ∀ i, φ (hom x i) = (x i - x a) ⬝ᵥ u := fun i => by
      show u ⬝ᵥ (x i - (1 : ℝ) • x a) = _
      rw [one_smul, dotProduct_comm]
    have φZ : ∀ i ∈ Z, φ (hom x i) = 0 := fun i hi => by
      rw [φv]
      have : x i - x a ∈ Submodule.span ℝ (Set.range g) := by rw [hs]; exact Submodule.subset_span ⟨x i, ⟨i, hi, rfl⟩, rfl⟩
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ u = 0) ?_ (zero_dotProduct _) (fun a b _ _ h1 h2 => by rw [add_dotProduct, h1, h2, add_zero]) (fun c a _ h => by rw [smul_dotProduct, h, smul_zero]) this
      rintro _ ⟨j, rfl⟩
      have := r1 (e j); rwa [hb2, e.symm_apply_apply] at this
    obtain ⟨t, ht⟩ := uq φ φZ
    have t0 : t = 0 := by
      have := φv k0
      rw [r2, ht, LinearMap.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (f1 k0 hk0).ne'
    apply u0
    funext i
    have := congrArg (fun ψ : Dual ℝ (Eh (m + 1)) => ψ (0, Pi.single i 1)) ht
    simpa [φ, dt, t0] using this
  choose! t ht using ml
  have t0 : t c ≠ 0 := fun q => c0 (by rw [ht c hc, q, zero_smul]; rfl)
  have val : HF x Z = (∑ k : V, if k ∈ Z then 0 else ∑ c : Fin (m + 1) → V, if ∀ i, c i ∈ Z then t c * t c * f (hom x k) else 0) • f := by
    unfold HF
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [zero_smul]
    · rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun c' _ => ?_
      split_ifs with h
      · rw [ht c' h, LinearMap.smul_apply, smul_smul, smul_eq_mul]; congr 1; ring
      · rw [zero_smul]
  have pos : 0 < ∑ k : V, if k ∈ Z then 0 else ∑ c : Fin (m + 1) → V, if ∀ i, c i ∈ Z then t c * t c * f (hom x k) else 0 := by
    have nn : ∀ k, k ∉ Z → ∀ c' : Fin (m + 1) → V, 0 ≤ if ∀ i, c' i ∈ Z then t c' * t c' * f (hom x k) else 0 := fun k hk c' => by
      split_ifs; exacts [mul_nonneg (mul_self_nonneg _) (f1 k hk).le, le_rfl]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · split_ifs with hk; exacts [le_rfl, Finset.sum_nonneg fun c' _ => nn k hk c']
    · rw [ite_eq_right hk0]
      refine Finset.sum_pos' (fun c' _ => nn k0 hk0 c') ⟨c, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left hc]; exact mul_pos (mul_self_pos.2 t0) (f1 k0 hk0)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rw [val, LinearMap.smul_apply, smul_eq_mul]
  · rw [f0 i hi, mul_zero]
  · exact mul_pos pos (f1 i hi)

theorem HF_nonneg (hx : IsPolytope x) {Z : Set V} (hZ : IsFacet x Z) (i : V) : 0 ≤ HF x Z (hom x i) := by
  by_cases h : i ∈ Z; exacts [((HF_form hx hZ).1 i h).ge, ((HF_form hx hZ).2 i h).le]

/-- a vector on which the forms of all facets through the face `K` vanish is in the span of `K` -/
theorem ker_face (hx : IsPolytope x) {K : Set V} (hK : IsFace x K) (z : Eh (m + 1)) (hz : ∀ Z, IsFacet x Z → K ⊆ Z → HF x Z z = 0) :
    z ∈ Submodule.span ℝ (hom x '' K) := by
  have fc : ∀ F : Fct x, IsFacet x F.1 := fun F => (isFacet_iff x hx F.1).2 F.2
  refine PT4.Sm2.face_span x (span_of_affine x hx.1) (fun F => HF x F.1) (fun F i => HF_nonneg hx (fc F) i) (fun F i => ⟨fun h => ?_, (HF_form hx (fc F)).1 i⟩) K hK z fun F hF => hz F.1 (fc F) hF
  by_contra q; exact ((HF_form hx (fc F)).2 i q).ne' h

/-- the forms of the `d` facets at a simple vertex are independent: for each of them there is a vector on which it is `1` and the others are `0` -/
theorem dual_vec (hx : IsPolytope x) {v : V} (P1 : Nat.card {Z : Set V // IsFacet x Z ∧ v ∈ Z} = m + 1) {Z : Set V} (hZ : IsFacet x Z) (hv : v ∈ Z) :
    ∃ z : Eh (m + 1), HF x Z z = 1 ∧ ∀ Z', IsFacet x Z' → v ∈ Z' → Z' ≠ Z → HF x Z' z = 0 := by
  let I := {Z : Set V // IsFacet x Z ∧ v ∈ Z}
  let φ : I → Dual ℝ (Eh (m + 1)) := fun F => HF x F.1
  have hv0 : hom x v ≠ 0 := fun q => one_ne_zero (congrArg Prod.fst q)
  -- the common kernel is the line of `v`
  have ker : (Submodule.span ℝ (Set.range φ)).dualCoannihilator = Submodule.span ℝ {hom x v} := by
    refine le_antisymm (fun z hz => ?_) ?_
    · have := ker_face hx (face_vertex x hx.2 v) z fun Z h1 h2 => (Submodule.mem_dualCoannihilator z).1 hz _ (Submodule.subset_span ⟨⟨Z, h1, h2 rfl⟩, rfl⟩)
      rwa [Set.image_singleton] at this
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_dualCoannihilator]
      intro ψ hψ
      refine Submodule.span_induction (p := fun ψ _ => ψ (hom x v) = 0) ?_ rfl (fun a b _ _ h1 h2 => by rw [LinearMap.add_apply, h1, h2, add_zero]) (fun c a _ h => by rw [LinearMap.smul_apply, h, smul_zero]) hψ
      rintro _ ⟨F, rfl⟩; exact (HF_form hx F.2.1).1 v F.2.2
  have r1 : finrank ℝ (Submodule.span ℝ (Set.range φ)) = m + 1 := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (Set.range φ))
    rw [ker, finrank_span_singleton hv0, finrank_Eh] at h1; omega
  have li : LinearIndependent ℝ φ := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, r1, ← Nat.card_eq_fintype_card]; exact P1
  -- a dual vector
  have hs := li.linearIndepOn_id
  let F0 : I := ⟨Z, hZ, hv⟩
  have nm : φ F0 ∉ Submodule.span ℝ (φ '' {F0}ᶜ) := by
    have := (linearIndependent_iff_notMem_span.1 li) F0
    rwa [← Set.compl_eq_univ_sdiff] at this
  haveI : Module.Finite ℝ (ℝ × (Fin (m + 1) → ℝ)) := inferInstance
  haveI : Module.IsReflexive ℝ (Eh (m + 1)) := inferInstanceAs (Module.IsReflexive ℝ (ℝ × (Fin (m + 1) → ℝ)))
  obtain ⟨ξ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nm inferInstance
  let z0 := (Module.evalEquiv ℝ (Eh (m + 1))).symm ξ
  have hz0 : ∀ ψ : Dual ℝ (Eh (m + 1)), ψ z0 = ξ ψ := fun ψ => LinearMap.congr_fun ((Module.evalEquiv ℝ (Eh (m + 1))).apply_symm_apply ξ) ψ
  refine ⟨(ξ (φ F0))⁻¹ • z0, ?_, fun Z' a b c => ?_⟩
  · rw [map_smul, hz0, smul_eq_mul]; exact inv_mul_cancel₀ h1
  · have : ξ (φ ⟨Z', a, b⟩) ∈ (Submodule.span ℝ (φ '' {F0}ᶜ)).map ξ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨Z', a, b⟩, fun q => c (congrArg Subtype.val q), rfl⟩)
    rw [h2, Submodule.mem_bot] at this
    rw [map_smul, hz0, show HF x Z' = φ ⟨Z', a, b⟩ from rfl, this, smul_zero]

end

/-! ### Isometries -/
/-- the action `g(t, x) = (t, gx)` on `E` -/
def ac {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Eh d →ₗ[ℝ] Eh d := LinearMap.prodMap LinearMap.id M.mulVecLin

theorem ac_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (z : Eh d) : ac M z = (z.1, M *ᵥ z.2) := rfl

theorem ac_hom {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {W : Type} (x : W → Fin d → ℝ) (i : W) : ac M (hom x i) = (1, M *ᵥ x i) := rfl

theorem dl_iso {W : Type} {x : V → Fin (m + 1) → ℝ} {x' : W → Fin (m + 1) → ℝ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {f : V → W} (h : ∀ a, x' (f a) = M *ᵥ x a) (c : Fin (m + 1) → V) (z : Eh (m + 1)) :
    dl x' (f ∘ c) (ac M z) = M.det * dl x c z := by
  rw [dl_apply, dl_apply, mul_comm, ← Matrix.det_transpose M, ← Matrix.det_mul]
  congr 1
  ext i j
  have key : ∀ u : Fin (m + 1) → ℝ, (M *ᵥ u) j = ∑ k, u k * Mᵀ k j := fun u => by
    show ∑ k, M j k * u k = _
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [Matrix.mul_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Mt_last, Mt_last, ← key, Matrix.mulVec_sub, Matrix.mulVec_smul, ac_apply, Function.comp_apply, h]
  · rw [Mt_cs, Mt_cs, ← key, Matrix.mulVec_sub, Function.comp_apply, Function.comp_apply, h, h]

/-- `H_{gF}[gy](gx) = H_F[y](x)` -/
theorem HF_iso [Fintype V] {x x' : V → Fin (m + 1) → ℝ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : M.det * M.det = 1) (σ : Equiv.Perm V) (h : ∀ a, x' (σ a) = M *ᵥ x a) (Z : Set V) (z : Eh (m + 1)) :
    HF x' (σ '' Z) (ac M z) = HF x Z z := by
  have mem : ∀ k, σ k ∈ σ '' Z ↔ k ∈ Z := fun k => σ.injective.mem_set_image
  have hh : ∀ k, hom x' (σ k) = ac M (hom x k) := fun k => by rw [ac_hom, ← h]
  unfold HF
  rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ Z
  · rw [ite_eq_left hk, ite_eq_left ((mem k).2 hk)]; rfl
  rw [ite_eq_right hk, ite_eq_right (fun q => hk ((mem k).1 q)), LinearMap.sum_apply, LinearMap.sum_apply, ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin (m + 1))) σ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (Equiv.arrowCongr (Equiv.refl (Fin (m + 1))) σ) c = σ ∘ c := rfl
  rw [e]
  have q : (∀ i, (σ ∘ c) i ∈ σ '' Z) ↔ ∀ i, c i ∈ Z := forall_congr' fun i => mem _
  by_cases hc : ∀ i, c i ∈ Z
  · rw [ite_eq_left hc, ite_eq_left (q.2 hc), LinearMap.smul_apply, LinearMap.smul_apply, hh, dl_iso h, dl_iso h, smul_eq_mul, smul_eq_mul]
    linear_combination (dl x c (hom x k) * dl x c z) * hM
  · rw [ite_eq_right hc, ite_eq_right (fun r => hc (q.1 r))]; rfl

end PL.N2

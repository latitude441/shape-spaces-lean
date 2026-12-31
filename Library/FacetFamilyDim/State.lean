/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Frame
public import Library.FacetEveryDimension.Real
public import Library.FacetFamilyEveryType.Statereg
public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Glue
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The state is a quotient of polynomials in the coordinates of a realization, in every dimension.
The form of a facet is det(W_(v 0), .., W_(v D), .) for D + 1 vertices of it. For the D forms H_s of an edge and two cuts r, r' of it: det(H, E^r, E^r') = e e c (q_r' - q_r) det(H, S, t); this is a bilinear alternating function of the last two rows. The quotient 2 [0m][12] / ([0m][12] - [01][2m]) is q_m, all unknown factors cancel; one sum of squares serves all choices of vertices.

Notes on the statements. Every realization; no limit, no choice of a chart near a point. The class of functions is any `Alg` (continuous functions, functions regular over Q). No cited theorem.

=== STATEMENTS
* state_P, homeo_end : If the vertices of a realization are a linear image of the rays of the state st, up to positive factors, then each coordinate of st lies in each class of functions that contains the coordinates of the realization and is closed under the field operations and sums (`state_P`). A family with exactly one state for each realization gives a homeomorphism of the class space onto the space of states (`homeo_end`).
* sep : a form that is 0 on all rays is 0
* br_zero : a vector that is 0 on D + 2 independent vectors is 0
* five : D + 1 vertices on a facet and one off it
* br_scale : The determinant of D + 2 forms after a linear bijection
* ecr_br : Two cuts of an edge and its D forms
* W_sep : a form on R^5 that is 0 on all vertices of a realization is 0
* form_any : For ANY four vertices on a facet
* form_ex : a good choice of four vertices
-/

/-! # Facet family dim: state

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm PT4.Fp PT4.Topo

open PT4.Fa (qr)

open PT4.Fr (many)

/-- a form that is 0 on all rays is 0 -/
theorem _root_.PT4.Dm.Pol.sep {m : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV m} {h : φ → EV m} (P : Pol x h) (F : φ) {z : EV m} (hz : ∀ i, z ⬝ᵥ x i = 0) : z = 0 := by
  obtain ⟨c, hc⟩ := P.kf F z fun i _ => hz i
  obtain ⟨i, hi⟩ := P.nz F
  have := hz i
  rw [hc, smul_dotProduct, smul_eq_mul] at this
  rw [hc, (mul_eq_zero.1 this).resolve_right hi.ne', zero_smul]

/-- the determinant of D + 2 vectors -/
noncomputable def br {D : ℕ} (a : Fin (D + 2) → EV (D + 2)) : ℝ := Matrix.det (fun i j => a i j : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ)

/-- det(v_0, .., v_D, .) as a form -/
noncomputable def aF {D : ℕ} (v : Fin (D + 1) → EV (D + 2)) : EV (D + 2) := fun i => br (Fin.snoc v (Pi.single i 1))

theorem aF_dot {D : ℕ} (v : Fin (D + 1) → EV (D + 2)) (x : EV (D + 2)) : aF v ⬝ᵥ x = br (Fin.snoc v x) := by
  let A : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun i j => (Fin.snoc v 0 : Fin (D + 2) → EV (D + 2)) i j
  have key : ∀ x : EV (D + 2), br (Fin.snoc v x) = Matrix.cramer Aᵀ x (Fin.last (D + 1)) := fun x => by
    rw [Matrix.cramer_transpose_apply]
    unfold br; congr 1
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Matrix.updateRow_self, Fin.snoc_last]
    · rw [Matrix.updateRow_ne (show k.castSucc ≠ Fin.last (D + 1) from (Fin.castSucc_lt_last k).ne)]
      simp only [A, Fin.snoc_castSucc]
  rw [key]
  have h2 : Matrix.cramer Aᵀ x (Fin.last (D + 1)) = ∑ i, x i • Matrix.cramer Aᵀ (fun j => if i = j then 1 else 0) (Fin.last (D + 1)) := by
    have h := congrFun (LinearMap.pi_apply_eq_sum_univ (Matrix.cramer Aᵀ) x) (Fin.last (D + 1))
    rw [h, Finset.sum_apply]; rfl
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  show x i * br (Fin.snoc v (Pi.single i 1)) = _
  rw [key]
  have : (Pi.single i 1 : EV (D + 2)) = fun j => if i = j then 1 else 0 := by funext j; rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl
  rw [this]

theorem aF_v {D : ℕ} (v : Fin (D + 1) → EV (D + 2)) (k : Fin (D + 1)) : aF v ⬝ᵥ v k = 0 := by
  rw [aF_dot]
  exact Matrix.det_zero_of_row_eq (i := k.castSucc) (j := Fin.last (D + 1)) (Fin.castSucc_lt_last k).ne (by funext j; simp only [Fin.snoc_castSucc, Fin.snoc_last])

/-- a vector that is 0 on D + 2 independent vectors is 0 -/
theorem br_zero {D : ℕ} {a : Fin (D + 2) → EV (D + 2)} (h : br a ≠ 0) {y : EV (D + 2)} (hy : ∀ i, a i ⬝ᵥ y = 0) : y = 0 := by
  by_contra k
  exact h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, k, funext hy⟩)

section

variable {D : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ]

/-- D + 1 vertices on a facet and one off it -/
theorem five {x : ι → EV (D + 2)} {h : φ → EV (D + 2)} (P : Pol x h) (F : φ) : ∃ (v : Fin (D + 1) → ι) (v5 : ι), (∀ k, h F ⬝ᵥ x (v k) = 0) ∧ br (Fin.snoc (fun k => x (v k)) (x v5)) ≠ 0 := by
  classical
  obtain ⟨v5, h5⟩ := P.nz F
  set T : Set (EV (D + 2)) := x '' {i | h F ⬝ᵥ x i = 0} with hT
  set S := Submodule.span ℝ T with hS
  have Sz : ∀ y ∈ S, h F ⬝ᵥ y = 0 := by
    intro y hy
    have : S ≤ LinearMap.ker (vd (h F)) := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hi)
    exact this hy
  have cpl : IsCompl S (Submodule.span ℝ {x v5}) := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
    refine ⟨fun y y1 y2 => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 y2
      have := Sz _ y1
      rw [dotProduct_smul, smul_eq_mul] at this
      rw [(mul_eq_zero.1 this).resolve_right h5.ne', zero_smul]
    · by_contra hne
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      obtain ⟨z, hz⟩ : ∃ z : EV (D + 2), ∀ y, f y = z ⬝ᵥ y := ⟨fun i => f (Pi.single i 1), fun y => by
        rw [LinearMap.pi_apply_eq_sum_univ f y]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, mul_comm]; congr 2; funext j; rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl⟩
      obtain ⟨c, hc⟩ := P.kf F z fun i hi => by rw [← hz]; exact hle (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩))
      have : f (x v5) = 0 := hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      rw [hz, hc, smul_dotProduct, smul_eq_mul] at this
      apply hf
      refine LinearMap.ext fun y => ?_
      rw [hz, hc, (mul_eq_zero.1 this).resolve_right h5.ne', zero_smul, zero_dotProduct]; rfl
  have x5 : x v5 ≠ 0 := by rintro e; rw [e, dotProduct_zero] at h5; exact lt_irrefl _ h5
  have r4 : finrank ℝ S = D + 1 := by
    have := Submodule.finrank_add_eq_of_isCompl cpl
    rw [finrank_span_singleton x5] at this
    simp at this; omega
  obtain ⟨f, hf, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ T
  let e := finCongr r4
  choose w hw1 hw2 using fun k : Fin (D + 1) => hf (e.symm k)
  refine ⟨w, v5, hw1, fun hd => ?_⟩
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hy' : ∀ i, (Fin.snoc (fun k => x (w k)) (x v5) : Fin (D + 2) → EV (D + 2)) i ⬝ᵥ y = 0 := fun i => congrFun hy i
  have a1 : ∀ k, y ⬝ᵥ f k = 0 := fun k => by
    have := hy' (e k).castSucc
    rw [Fin.snoc_castSucc, hw2, dotProduct_comm] at this
    simpa using this
  have a2 : ∀ z ∈ S, y ⬝ᵥ z = 0 := by
    intro z hz
    have hz : z ∈ Submodule.span ℝ (Set.range f) := by rw [hs]; exact hz
    have : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (vd y) := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact a1 i)
    exact this hz
  obtain ⟨c, hc⟩ := P.kf F y fun i hi => a2 _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have := hy' (Fin.last (D + 1))
  rw [Fin.snoc_last, dotProduct_comm, hc, smul_dotProduct, smul_eq_mul] at this
  exact y0 (by rw [hc, (mul_eq_zero.1 this).resolve_right h5.ne', zero_smul])

end

/-- the determinant of D + 2 forms after a linear bijection -/
theorem br_scale {D : ℕ} {a b : Fin (D + 2) → EV (D + 2)} {l : Fin (D + 2) → ℝ} (g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (h : ∀ i y, a i ⬝ᵥ g y = l i * (b i ⬝ᵥ y)) : br a * LinearMap.det g.toLinearMap = (∏ i, l i) * br b := by
  let A : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun i j => a i j
  let B : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun i j => b i j
  have e : A * LinearMap.toMatrix' g.toLinearMap = Matrix.diagonal l * B := by
    ext i j
    rw [Matrix.diagonal_mul]
    have := h i (Pi.single j 1)
    rw [dotProduct_single, mul_one] at this
    rw [← this, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.toMatrix'_apply]
    congr 2
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, LinearMap.det_toMatrix'] at this
  exact this

/-- D forms and two more -/
def bk {D : ℕ} {α : Type} (H : Fin D → α) (a b : α) : Fin (D + 2) → α := Fin.snoc (Fin.snoc H a : Fin (D + 1) → α) b

theorem bk_map {D : ℕ} {α β : Type} (f : α → β) (H : Fin D → α) (a b : α) (i) : bk (fun s => f (H s)) (f a) (f b) i = f (bk H a b i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [bk]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [bk]

theorem bk_all {D : ℕ} {α : Type} {H : Fin D → α} {a b : α} {P : Fin (D + 2) → α → Prop} (h1 : ∀ s, P s.castSucc.castSucc (H s)) (h2 : P (Fin.last D).castSucc a) (h3 : P (Fin.last (D + 1)) b) (i) : P i (bk H a b i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [bk] using h3
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [bk] using h2
    · simpa [bk] using h1 k

theorem bk_prod {D : ℕ} (l : Fin D → ℝ) (a b : ℝ) : ∏ i, bk l a b i = (∏ s, l s) * a * b := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; simp [bk]

theorem bk_lin {D : ℕ} (H : Fin D → EV (D + 2)) (a b : EV (D + 2)) : br (bk H a b) = aF (Fin.snoc H a) ⬝ᵥ b := (aF_dot _ _).symm

theorem bk_swap {D : ℕ} (H : Fin D → EV (D + 2)) (a b : EV (D + 2)) : br (bk H b a) = -br (bk H a b) := by
  have h := (Matrix.detRowAlternating (n := Fin (D + 2)) (R := ℝ)).map_swap (bk H a b) (i := (Fin.last D).castSucc) (j := Fin.last (D + 1)) (Fin.castSucc_lt_last _).ne
  have e : bk H a b ∘ Equiv.swap (Fin.last D).castSucc (Fin.last (D + 1)) = bk H b a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [bk]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [bk]
      · have h1 : k.castSucc.castSucc ≠ (Fin.last D).castSucc := fun e => (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ e)
        have h2 : k.castSucc.castSucc ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [bk]
  rw [e] at h; exact h

/-- two cuts of an edge and its D forms -/
theorem ecr_br {D : ℕ} {μ : Type} (α : Fin 3 ⊕ μ → Fin D → ℝ) (e c : ℝ) (q : μ → ℝ) (H : Fin D → EV (D + 2)) (S t : EV (D + 2)) (r r' : Fin 3 ⊕ μ) :
    br (bk H (EcR α e c q H S t r) (EcR α e c q H S t r')) = e * e * c * (qr q r' - qr q r) * br (bk H S t) := by
  have E : ∀ a r, br (bk H a (EcR α e c q H S t r)) = -e * (br (bk H a S) + c * qr q r * br (bk H a t)) := fun a r => by
    have z : ∀ s, aF (Fin.snoc H a) ⬝ᵥ H s = 0 := fun s => by have := aF_v (Fin.snoc H a) s.castSucc; rwa [Fin.snoc_castSucc] at this
    rw [bk_lin, bk_lin, bk_lin, dotProduct_comm, EcR_dot, Finset.sum_eq_zero fun s _ => by rw [dotProduct_comm, z, mul_zero], dotProduct_comm S, dotProduct_comm t]; ring
  have z : ∀ a, br (bk H a a) = 0 := fun a => by have := bk_swap H a a; linarith
  rw [E, bk_swap H S, bk_swap H t, E, E, z, z, bk_swap H S t]; ring

section

variable {D : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV (D + 2)} {h : φ → EV (D + 2)} (P : Pol x h) {W : ι → EV (D + 2)} {g : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {k : ι → ℝ} (hW : ∀ i, 0 < k i ∧ W i = k i • g (x i))

include P hW

theorem form_key {F : φ} {v : Fin (D + 1) → ι} {v5 : ι} (h1 : ∀ k, h F ⬝ᵥ x (v k) = 0) (hz : br (Fin.snoc (fun k => W (v k)) (W v5)) ≠ 0) : ∃ l : ℝ, l ≠ 0 ∧ ∀ y, (aF fun k => W (v k)) ⬝ᵥ g y = l * (h F ⬝ᵥ y) := by
  obtain ⟨g', hg'⟩ := PT4.Du.adj g.symm
  set t := g' (h F) with ht
  have tv : ∀ y, t ⬝ᵥ g y = h F ⬝ᵥ y := fun y => by rw [ht, hg', LinearEquiv.symm_apply_apply]
  have t0 : ∀ i, t ⬝ᵥ W i = k i * (h F ⬝ᵥ x i) := fun i => by rw [(hW i).2, dotProduct_smul, smul_eq_mul, tv]
  have t4 : ∀ i, t ⬝ᵥ W (v i) = 0 := fun i => by rw [t0, h1 i, mul_zero]
  have t5 : t ⬝ᵥ W v5 ≠ 0 := fun e => by
    have : t = 0 := br_zero hz fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last, dotProduct_comm]; exact e
      · rw [Fin.snoc_castSucc, dotProduct_comm]; exact t4 k
    obtain ⟨i, hi⟩ := P.nz F
    rw [← tv, this, zero_dotProduct] at hi; exact lt_irrefl _ hi
  set d := br (Fin.snoc (fun k => W (v k)) (W v5)) with hd
  have e : (t ⬝ᵥ W v5) • (aF fun k => W (v k)) - d • t = 0 := br_zero hz fun i => by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last, dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_dotProduct, aF_dot, smul_eq_mul, smul_eq_mul, ← hd]; ring
    · rw [Fin.snoc_castSucc, dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_dotProduct, aF_v (fun k => W (v k)) k, t4]; simp
  refine ⟨d / (t ⬝ᵥ W v5), div_ne_zero hz t5, fun y => ?_⟩
  have := congrArg (· ⬝ᵥ g y) e
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, tv] at this
  rw [div_mul_eq_mul_div, eq_div_iff t5]; linear_combination this

/-- a form on R^5 that is 0 on all vertices of a realization is 0 -/
theorem W_sep (F0 : φ) {z : EV (D + 2)} (hz : ∀ i, z ⬝ᵥ W i = 0) : z = 0 := by
  obtain ⟨g', hg'⟩ := PT4.Du.adj g
  have a1 : g' z = 0 := P.sep F0 fun i => by
    have := hz i
    rw [(hW i).2, dotProduct_smul, smul_eq_mul] at this
    rw [hg']; exact (mul_eq_zero.1 this).resolve_left (hW i).1.ne'
  have a2 : ∀ w, z ⬝ᵥ w = 0 := fun w => by
    have := hg' z (g.symm w)
    rw [a1, zero_dotProduct, LinearEquiv.apply_symm_apply] at this; exact this.symm
  exact funext fun i => by have := a2 (Pi.single i 1); rwa [dotProduct_single, mul_one] at this

/-- for ANY four vertices on a facet -/
theorem form_any {F : φ} {v : Fin (D + 1) → ι} (h1 : ∀ k, h F ⬝ᵥ x (v k) = 0) : ∃ l : ℝ, ∀ y, (aF fun k => W (v k)) ⬝ᵥ g y = l * (h F ⬝ᵥ y) := by
  by_cases H : ∃ v5, br (Fin.snoc (fun k => W (v k)) (W v5)) ≠ 0
  · obtain ⟨v5, h5⟩ := H
    obtain ⟨l, -, hl⟩ := form_key P hW h1 h5
    exact ⟨l, hl⟩
  · push Not at H
    have : (aF fun k => W (v k)) = 0 := W_sep P hW F fun i => by rw [aF_dot]; exact H i
    exact ⟨0, fun y => by rw [this, zero_dotProduct, zero_mul]⟩

/-- a good choice of four vertices -/
theorem form_ex (F : φ) : ∃ v : Fin (D + 1) → ι, (∀ k, h F ⬝ᵥ x (v k) = 0) ∧ ∃ l : ℝ, l ≠ 0 ∧ ∀ y, (aF fun k => W (v k)) ⬝ᵥ g y = l * (h F ⬝ᵥ y) := by
  obtain ⟨v, v5, h1, h2⟩ := five P F
  refine ⟨v, h1, form_key P hW (v5 := v5) h1 fun e => ?_⟩
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  have hy' : ∀ i, (Fin.snoc (fun k => W (v k)) (W v5) : Fin (D + 2) → EV (D + 2)) i ⬝ᵥ y = 0 := fun i => congrFun hy i
  obtain ⟨g', hg'⟩ := PT4.Du.adj g
  have a0 : ∀ i, y ⬝ᵥ W i = 0 → g' y ⬝ᵥ x i = 0 := fun i hi => by
    rw [(hW i).2, dotProduct_smul, smul_eq_mul] at hi
    rw [hg']; exact (mul_eq_zero.1 hi).resolve_left (hW i).1.ne'
  have a1 : g' y = 0 := br_zero h2 fun i => by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last, dotProduct_comm]; exact a0 _ (by have := hy' (Fin.last (D + 1)); rwa [Fin.snoc_last, dotProduct_comm] at this)
    · rw [Fin.snoc_castSucc, dotProduct_comm]; exact a0 _ (by have := hy' k.castSucc; rwa [Fin.snoc_castSucc, dotProduct_comm] at this)
  have a2 : ∀ w, y ⬝ᵥ w = 0 := fun w => by
    have := hg' y (g.symm w)
    rw [a1, zero_dotProduct, LinearEquiv.apply_symm_apply] at this; exact this.symm
  exact y0 (funext fun i => by have := a2 (Pi.single i 1); rwa [dotProduct_single, mul_one] at this)

end

section

variable {D : ℕ} {ι φ μ : Type} [Fintype ι] [Fintype φ] [Fintype μ] {K : Set (μ → ℝ)} {X : Type} {Pr : (X → ℝ) → Prop} (hP : Alg Pr) {x : K → ι → EV (D + 2)} {h : K → φ → EV (D + 2)} (P : ∀ j, Pol (x j) (h j))
  (tab : ∀ j j' F i, h j F ⬝ᵥ x j i = 0 ↔ h j' F ⬝ᵥ x j' i = 0)
  {W : X → ι → EV (D + 2)} (Wc : ∀ i a, Pr fun z => W z i a) {st : X → K} {g : X → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {k : X → ι → ℝ} (hW : ∀ z i, 0 < k z i ∧ W z i = k z i • g z (x (st z) i))
  (F : Fin D → φ) (R : Fin 3 ⊕ μ → φ) {α : Fin 3 ⊕ μ → Fin D → ℝ} {e c : K → ℝ} {S t : K → EV (D + 2)} (e0 : ∀ y, 0 < e y) (c0 : ∀ y, 0 < c y)
  (hR : ∀ y r, h y (R r) = EcR α (e y) (c y) y.1 (fun i => h y (F i)) (S y) (t y) r)
  (tk : ∀ y z, (∀ i, h y (F i) ⬝ᵥ z = 0) → S y ⬝ᵥ z = 0 → t y ⬝ᵥ z = 0 → z = 0)

include hP P tab Wc hW e0 c0 hR tk

omit [Fintype μ] in
/-- THE STATE IS IN EACH CLASS OF FUNCTIONS THAT HAS THE COORDINATES OF THE REALIZATION -/
theorem state_P (m : μ) : Pr fun z => (st z).1 m := by
  classical
  -- a choice of four vertices on each facet
  let Ch : Type := {c : φ → Fin (D + 1) → ι // ∀ (z : X) F k, h (st z) F ⬝ᵥ x (st z) (c F k) = 0}
  have : Fintype Ch := Fintype.ofFinite _
  let a : Ch → φ → X → EV (D + 2) := fun c G z => aF fun k => W z (c.1 G k)
  let B : Ch → Fin 3 ⊕ μ → Fin 3 ⊕ μ → X → ℝ := fun c r r' z => br (bk (fun i => a c (F i) z) (a c (R r) z) (a c (R r') z))
  have ar : ∀ c G i, Pr fun z => a c G z i := fun c G i => by
    refine hP.det (M := fun z => fun i' j => (Fin.snoc (fun k => W z (c.1 G k)) (Pi.single i 1) : Fin (D + 2) → EV (D + 2)) i' j) fun i' j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) i'
    · simp only [Fin.snoc_last, Pi.single_apply]; split_ifs; exacts [hP.one, hP.zero]
    · simp only [Fin.snoc_castSucc]; exact Wc _ _
  have Br : ∀ c r r', Pr (B c r r') := fun c r r' =>
    hP.det (M := fun z => fun i' j => (bk (fun i => a c (F i) z) (a c (R r) z) (a c (R r') z) : Fin (D + 2) → EV (D + 2)) i' j) fun i' j => by
      have := bk_all (H := fun i => a c (F i)) (a := a c (R r)) (b := a c (R r')) (P := fun _ u => ∀ j, Pr fun z => u z j) (fun s => ar _ _) (ar _ _) (ar _ _) i' j
      have e : (fun z => (bk (fun i => a c (F i) z) (a c (R r) z) (a c (R r') z) : Fin (D + 2) → EV (D + 2)) i' j) = fun z => bk (fun i => a c (F i)) (a c (R r)) (a c (R r')) i' z j := by
        funext z; exact congrFun (bk_map (fun u : X → EV (D + 2) => u z) (fun i => a c (F i)) (a c (R r)) (a c (R r')) i') j
      rw [e]; exact this
  -- the value of B
  let Dz : X → ℝ := fun z => e (st z) * e (st z) * c (st z) * br (bk (fun i => h (st z) (F i)) (S (st z)) (t (st z))) / LinearMap.det (g z).toLinearMap
  have D0 : ∀ z, Dz z ≠ 0 := fun z => by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (e0 _).ne' (e0 _).ne') (c0 _).ne') fun E => ?_) (LinearEquiv.isUnit_det' (g z)).ne_zero
    obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 E
    have hw' : ∀ i, bk (fun i => h (st z) (F i)) (S (st z)) (t (st z)) i ⬝ᵥ w = 0 := fun i => congrFun hw i
    exact w0 (tk _ w (fun i => by have := hw' i.castSucc.castSucc; simpa [bk] using this) (by have := hw' (Fin.last D).castSucc; simpa [bk] using this) (by have := hw' (Fin.last (D + 1)); simpa [bk] using this))
  have val : ∀ (c' : Ch) (z : X) (l : φ → ℝ), (∀ G y, a c' G z ⬝ᵥ g z y = l G * (h (st z) G ⬝ᵥ y)) → ∀ r r', B c' r r' z = l (R r) * l (R r') * ((∏ i, l (F i)) * Dz z) * (qr (st z).1 r' - qr (st z).1 r) := fun c' z l hl r r' => by
    have dg : LinearMap.det (g z).toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' (g z)).ne_zero
    have h1 := br_scale (a := bk (fun i => a c' (F i) z) (a c' (R r) z) (a c' (R r') z)) (b := bk (fun i => h (st z) (F i)) (h (st z) (R r)) (h (st z) (R r'))) (l := bk (fun i => l (F i)) (l (R r)) (l (R r'))) (g z) (fun i w => by
      have e1 := bk_map (fun G => a c' G z) F (R r) (R r') i
      have e2 := bk_map (fun G => h (st z) G) F (R r) (R r') i
      have e3 := bk_map (fun G => l G) F (R r) (R r') i
      simp only [e1, e2, e3]; exact hl _ _)
    have h2 := ecr_br α (e (st z)) (c (st z)) (st z).1 (fun i => h (st z) (F i)) (S (st z)) (t (st z)) r r'
    rw [← hR, ← hR] at h2
    rw [h2] at h1
    rw [bk_prod] at h1
    show br _ = _
    rw [eq_div_of_mul_eq dg h1]
    simp only [Dz]
    ring
  refine many (J := Ch) hP (num := fun c z => 2 * (B c (.inl 0) (.inr m) z * B c (.inl 1) (.inl 2) z)) (den := fun c z => B c (.inl 0) (.inr m) z * B c (.inl 1) (.inl 2) z - B c (.inl 0) (.inl 1) z * B c (.inl 2) (.inr m) z)
    (fun c => hP.mul (by have := hP.rat 2; exact_mod_cast this) (hP.mul (Br _ _ _) (Br _ _ _))) (fun c => hP.sub (hP.mul (Br _ _ _) (Br _ _ _)) (hP.mul (Br _ _ _) (Br _ _ _))) (fun c' z => ?_) fun z => ?_
  · choose l hl using fun G => form_any (P (st z)) (hW z) (F := G) (v := c'.1 G) (c'.2 z G)
    simp only [val c' z l hl]
    simp [qr]; ring
  · choose v v1 l l0 hl using fun G => form_ex (P (st z)) (hW z) G
    let c' : Ch := ⟨v, fun z' G k => (tab _ _ _ _).1 (v1 G k)⟩
    refine ⟨c', ?_⟩
    have := val c' z l hl
    simp only [this]
    have e1 : ∀ p r0 r1 r2 rm q : ℝ, r0 * rm * p * (q - 0) * (r1 * r2 * p * (2 - 1)) - r0 * r1 * p * (1 - 0) * (r2 * rm * p * (q - 2)) = 2 * (r0 * r1 * r2 * rm * (p * p)) := fun p r0 r1 r2 rm q => by ring
    have p0 : (∏ i, l (F i)) * Dz z ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => l0 _) (D0 z)
    have := e1 ((∏ i, l (F i)) * Dz z) (l (R (.inl 0))) (l (R (.inl 1))) (l (R (.inl 2))) (l (R (.inr m))) ((st z).1 m)
    refine ne_of_eq_of_ne (Eq.trans ?_ this) (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (l0 _) (l0 _)) (l0 _)) (l0 _)) (mul_ne_zero p0 p0)))
    simp [qr]

end

open PT4.G in
/-- from families to homeomorphisms -/
theorem homeo_end {d : ℕ} {K V : Type} [TopologicalSpace K] [Fintype V] {Q : K → V → Fin d → ℝ} (Qp : ∀ y, PU6.IsPolytope (Q y)) (Qk : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V))
    (Qi : ∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') (Qe : ∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ)
    (Qc : ∀ i a, Continuous fun y => Q y i a) (sc : ∀ (X : Type) [TopologicalSpace X] (W : X → V → Fin d → ℝ) (st : X → K), (∀ i a, Continuous fun z => W z i a) → (∀ z, PU6.IsProjIso (Q (st z)) (W z) (Equiv.refl V)) → Continuous st) (y0 : K) :
    ∃ Θ : Cls (Q y0) ≃ₜ K, ∀ (w : PT4.G.Real (Q y0)) (y : K), Θ (cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V) := by
  choose st hs uq using fun w : PT4.G.Real (Q y0) => Qe y0 V w.1 (Equiv.refl V) w.2.2
  have stc : Continuous st := sc _ (fun w => w.1) st (fun i a => (continuous_apply a).comp ((continuous_apply i).comp continuous_subtype_val)) hs
  let q : K → PT4.G.Real (Q y0) := fun y => ⟨Q y, Qp y, Qk y0 y⟩
  have qc : Continuous q := Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => Qc i a) _
  have wd : ∀ w w' : PT4.G.Real (Q y0), PU6.IsProjIso w.1 w'.1 (Equiv.refl V) → st w = st w' := fun w w' h => uq w' _ (proj_trans (hs w) h)
  let f : Cls (Q y0) → K := Quotient.lift st wd
  have fc : Continuous f := stc.quotient_lift wd
  have clc : Continuous (cl : PT4.G.Real (Q y0) → Cls (Q y0)) := continuous_quotient_mk'
  refine ⟨⟨⟨f, fun y => cl (q y), ?_, fun y => ?_⟩, fc, clc.comp qc⟩, fun w y => ⟨?_, fun h => (uq w y h).symm⟩⟩
  · intro k
    induction k using Quotient.inductionOn with
    | h w => exact Quotient.sound (hs w)
  · exact (uq (q y) y ((Qi y y).2 rfl)).symm
  · rintro rfl; exact hs w

end PT4.Fdm

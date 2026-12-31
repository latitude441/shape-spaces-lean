/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.State
public import Library.FacetFamilyEveryType.Forms
public import Library.FacetEveryDimension.Prism

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The facet forms of a family are regular over Q, in every dimension.
For D >= 4 the vertices of a facet that are independent at one y can be dependent at another y, so one determinant is not enough. Take d outside Z and all choices c of D names in Z. The form a_c = det(v_(c 1), .., v_(c D), .) is 0 on Z, so it is l_c times the true form f of the facet (perhaps l_c = 0), and l_c is not 0 for one c. The sum over c of a_c(v_d) a_c is (sum l_c^2) f(v_d) f, a positive multiple of f at each y, and its coefficients are polynomials in the coordinates.

Notes on the statements. S is any basic set; no choice of names that depends on y. No cited theorem.

=== STATEMENTS
* reg_facetD : Let D >= 1 and let F_y be D-polytopes with regular vertices, Z a facet of all of them. Then there are linear forms f_y, regular over Q in y, that are >= 0 on F_y and 0 at a vertex exactly if it lies in Z (`reg_facetD`).
* fc_sum : The sum over all choices is a positive multiple of the form of the facet
-/

/-! # Facet family dim: forms

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm PT4.Fp PT4.GConv PT4.Mk

open PT4Fin (Eh hom span_of_affine)

open PU6 (IsPolytope)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.det)

/-! ## 1. Vectors and forms -/
/-- the coordinates of a vector -/
def co {D : ℕ} (w : Eh D) : EV (D + 1) := Fin.cons w.1 w.2

theorem co_add {D : ℕ} (a b : Eh D) : co (a + b) = co a + co b := by funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem co_smul {D : ℕ} (c : ℝ) (a : Eh D) : co (c • a) = c • co a := by funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem co_sur {D : ℕ} (y : EV (D + 1)) : co ((y 0, fun k => y k.succ) : Eh D) = y := by funext i; refine Fin.cases rfl (fun _ => rfl) i

/-- the form of a vector -/
def fN {D : ℕ} (N : EV (D + 1)) : Dual ℝ (Eh D) where
  toFun w := N ⬝ᵥ co w
  map_add' a b := by rw [co_add, dotProduct_add]
  map_smul' c a := by rw [co_smul, dotProduct_smul]; rfl

theorem fN_app {D : ℕ} (N : EV (D + 1)) (w : Eh D) : fN N w = N ⬝ᵥ co w := rfl

/-- the vector of a form -/
def gv {D : ℕ} (g : Dual ℝ (Eh D)) : EV (D + 1) := Fin.cons (g (1, 0)) fun k => g (0, Pi.single k 1)

theorem gv_dot {D : ℕ} (g : Dual ℝ (Eh D)) (w : Eh D) : gv g ⬝ᵥ co w = g w := by
  have e : w = w.1 • ((1, 0) : Eh D) + ∑ k : Fin D, w.2 k • ((0, Pi.single k 1) : Eh D) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e, map_add, map_smul, map_sum]
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [gv, co, Fin.cons_zero, Fin.cons_succ, map_smul, smul_eq_mul]
  rw [mul_comm]; congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

section

variable {n : ℕ} {O : Type} {v : O → EV (n + 2)} {f : EV (n + 2)} {Z : Set O} (hf : ∀ b ∈ Z, f ⬝ᵥ v b = 0) {d : O} (hd : 0 < f ⬝ᵥ v d) (kf : ∀ z : EV (n + 2), (∀ b ∈ Z, z ⬝ᵥ v b = 0) → ∃ c : ℝ, z = c • f)

include hf hd kf

theorem fc_mul (c : Fin (n + 1) → Z) : ∃ l : ℝ, (aF fun k => v (c k)) = l • f := by
  refine kf _ fun b hb => ?_
  rw [aF_dot]
  by_contra h
  have : f = 0 := br_zero h fun i => by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last, dotProduct_comm]; exact hf b hb
    · rw [Fin.snoc_castSucc, dotProduct_comm]; exact hf _ (c k).2
  rw [this, zero_dotProduct] at hd; exact lt_irrefl _ hd

theorem fc_ex : ∃ c : Fin (n + 1) → Z, br (Fin.snoc (fun k => v (c k)) (v d)) ≠ 0 := by
  classical
  set T : Set (EV (n + 2)) := v '' Z with hT
  set S := Submodule.span ℝ T with hS
  have ker : ∀ y : EV (n + 2), (∀ t ∈ T, y ⬝ᵥ t = 0) → ∀ z ∈ S, y ⬝ᵥ z = 0 := fun y hy z hz => by
    refine Submodule.span_induction (p := fun z _ => y ⬝ᵥ z = 0) (fun t ht => hy t ht) (dotProduct_zero _) (fun a b _ _ h1 h2 => by rw [dotProduct_add, h1, h2, add_zero]) (fun c a _ h => by rw [dotProduct_smul, h, smul_zero]) hz
  have Sz := ker f (by rintro _ ⟨i, hi, rfl⟩; exact hf i hi)
  have cpl : IsCompl S (Submodule.span ℝ {v d}) := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
    refine ⟨fun y y1 y2 => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 y2
      have := Sz _ y1
      rw [dotProduct_smul, smul_eq_mul] at this
      rw [(mul_eq_zero.1 this).resolve_right hd.ne', zero_smul]
    · by_contra hne
      obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      obtain ⟨z, hz⟩ : ∃ z : EV (n + 2), ∀ y, g y = z ⬝ᵥ y := ⟨fun i => g (Pi.single i 1), fun y => by
        rw [LinearMap.pi_apply_eq_sum_univ g y]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, mul_comm]; congr 2; funext j; rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl⟩
      obtain ⟨c, hc⟩ := kf z fun i hi => by rw [← hz]; exact hle (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩))
      have : g (v d) = 0 := hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      rw [hz, hc, smul_dotProduct, smul_eq_mul] at this
      apply hg
      refine LinearMap.ext fun y => ?_
      rw [hz, hc, (mul_eq_zero.1 this).resolve_right hd.ne', zero_smul, zero_dotProduct]; rfl
  have x5 : v d ≠ 0 := by rintro e; rw [e, dotProduct_zero] at hd; exact lt_irrefl _ hd
  have r4 : finrank ℝ S = n + 1 := by
    have := Submodule.finrank_add_eq_of_isCompl cpl
    rw [finrank_span_singleton x5] at this
    simp at this; omega
  obtain ⟨g, hg, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ T
  let e := finCongr r4
  choose w hw1 hw2 using fun k : Fin (n + 1) => hg (e.symm k)
  refine ⟨fun k => ⟨w k, hw1 k⟩, fun hd' => ?_⟩
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd'
  have hy' : ∀ i, (Fin.snoc (fun k => v (w k)) (v d) : Fin (n + 2) → EV (n + 2)) i ⬝ᵥ y = 0 := fun i => congrFun hy i
  have a1 : ∀ k, y ⬝ᵥ g k = 0 := fun k => by
    have := hy' (e k).castSucc
    rw [Fin.snoc_castSucc, hw2, dotProduct_comm] at this
    simpa using this
  have a2 : ∀ z ∈ S, y ⬝ᵥ z = 0 := by
    intro z hz
    have hz : z ∈ Submodule.span ℝ (Set.range g) := by rw [hs]; exact hz
    refine Submodule.span_induction (p := fun z _ => y ⬝ᵥ z = 0) ?_ (dotProduct_zero _) (fun a b _ _ h1 h2 => by rw [dotProduct_add, h1, h2, add_zero]) (fun c a _ h => by rw [dotProduct_smul, h, smul_zero]) hz
    rintro _ ⟨i, rfl⟩; exact a1 i
  obtain ⟨c, hc⟩ := kf y fun i hi => a2 _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have := hy' (Fin.last (n + 1))
  rw [Fin.snoc_last, dotProduct_comm, hc, smul_dotProduct, smul_eq_mul] at this
  exact y0 (by rw [hc, (mul_eq_zero.1 this).resolve_right hd.ne', zero_smul])

/-- the sum over all choices is a positive multiple of the form of the facet -/
theorem fc_sum [Fintype O] : ∃ c : ℝ, 0 < c ∧ ∑ᶠ c : Fin (n + 1) → Z, ((aF fun k => v (c k)) ⬝ᵥ v d) • (aF fun k => v (c k)) = c • f := by
  classical
  have : Fintype (Fin (n + 1) → Z) := Fintype.ofFinite _
  choose l hl using fc_mul hf hd kf
  obtain ⟨c0, h0⟩ := fc_ex hf hd kf
  have l0 : l c0 ≠ 0 := fun e => h0 (by rw [← aF_dot, hl c0, e, zero_smul, zero_dotProduct])
  refine ⟨(∑ c, l c * l c) * (f ⬝ᵥ v d), mul_pos (Finset.sum_pos' (fun c _ => mul_self_nonneg _) ⟨c0, Finset.mem_univ _, mul_self_pos.2 l0⟩) hd, ?_⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => by rw [hl c, smul_dotProduct, smul_eq_mul, smul_smul]; congr 1; ring

end

section

variable {σ : Type} {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ}

/-- a family of forms that takes regular vectors to regular functions -/
def RegF (E0 H0 : Finset (MvPolynomial σ ℚ)) (f : Basic E0 H0 → Dual ℝ (Eh D)) : Prop :=
  ∀ w : Basic E0 H0 → Eh D, (Reg E0 H0 fun y => (w y).1) → (∀ k, Reg E0 H0 fun y => (w y).2 k) → Reg E0 H0 fun y => f y (w y)

theorem co_reg {w : Basic E0 H0 → Eh D} (h1 : Reg E0 H0 fun y => (w y).1) (h2 : ∀ k, Reg E0 H0 fun y => (w y).2 k) (i) : Reg E0 H0 fun y => co (w y) i := by
  refine Fin.cases ?_ (fun k => ?_) i
  exacts [h1, h2 k]

theorem fN_reg {N : Basic E0 H0 → EV (D + 1)} (h : ∀ i, Reg E0 H0 fun y => N y i) : RegF E0 H0 fun y => fN (N y) := fun _ h1 h2 => Reg.dot h (co_reg h1 h2)

theorem aF_reg {n : ℕ} {v : Basic E0 H0 → Fin (n + 1) → EV (n + 2)} (h : ∀ k i, Reg E0 H0 fun y => v y k i) (i) : Reg E0 H0 fun y => aF (v y) i := by
  show Reg E0 H0 fun y => Matrix.det (fun i' j => (Fin.snoc (v y) (Pi.single i 1) : Fin (n + 2) → EV (n + 2)) i' j)
  refine Reg.det fun i' j => ?_
  refine Fin.lastCases ?_ (fun k => ?_) i'
  · simp only [Fin.snoc_last, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  · simp only [Fin.snoc_castSucc]; exact h k j

variable {O : Type} [Fintype O] {F : Basic E0 H0 → O → Fin D → ℝ}

theorem hom_reg (Fr : ∀ i k, Reg E0 H0 fun y => F y i k) (b : O) : (Reg E0 H0 fun y => (hom (F y) b).1) ∧ ∀ k, Reg E0 H0 fun y => (hom (F y) b).2 k := ⟨Reg.one, Fr b⟩

/-- THE FACET FORMS ARE REGULAR -/
theorem reg_facetD (hD : 1 ≤ D) (hF : ∀ y, IsPolytope (F y)) (Fr : ∀ i k, Reg E0 H0 fun y => F y i k) {Z : Set O} (hZ : ∀ y, Vf (hom (F y)) Z) (hr : ∀ y, rk (hom (F y)) Z = D) :
    ∃ f : Basic E0 H0 → Dual ℝ (Eh D), RegF E0 H0 f ∧ ∀ y i, 0 ≤ f y (hom (F y) i) ∧ (f y (hom (F y) i) = 0 ↔ i ∈ Z) := by
  classical
  by_cases h : ∃ d, d ∉ Z
  swap
  · push Not at h
    exact ⟨fun _ => 0, fun _ _ _ => Reg.zero, fun y i => ⟨le_rfl, iff_of_true rfl (h i)⟩⟩
  obtain ⟨d, hd⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  let v : Basic E0 H0 → O → EV (n + 2) := fun y b => co (hom (F y) b)
  have vr : ∀ b i, Reg E0 H0 fun y => v y b i := fun b i => co_reg (hom_reg Fr b).1 (hom_reg Fr b).2 i
  let N : Basic E0 H0 → EV (n + 2) := fun y => ∑ᶠ c : Fin (n + 1) → Z, ((aF fun k => v y (c k)) ⬝ᵥ v y d) • (aF fun k => v y (c k))
  have : Fintype (Fin (n + 1) → Z) := Fintype.ofFinite _
  have Nr : ∀ i, Reg E0 H0 fun y => N y i := fun i => by
    have e : (fun y => N y i) = fun y => ∑ c : Fin (n + 1) → Z, ((aF fun k => v y (c k)) ⬝ᵥ v y d) * (aF fun k => v y (c k)) i := by
      funext y; simp only [N]; rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
    rw [e]
    have ar := fun (c : Fin (n + 1) → Z) => aF_reg (E0 := E0) (H0 := H0) (v := fun y k => v y (c k)) fun k i => vr _ _
    exact Reg.sum _ fun c => (Reg.dot (ar c) (vr d)).mul (ar c i)
  refine ⟨fun y => fN (N y), fN_reg Nr, fun y i => ?_⟩
  obtain ⟨g, g1, g2⟩ := hZ y
  have gd := g2 d hd
  obtain ⟨c, c0, hc⟩ := fc_sum (v := v y) (f := gv g) (Z := Z) (fun b hb => by show gv g ⬝ᵥ co _ = 0; rw [gv_dot]; exact g1 b hb) (d := d) (by show 0 < gv g ⬝ᵥ co _; rw [gv_dot]; exact gd) fun z hz => by
    refine ⟨z ⬝ᵥ v y d / g (hom (F y) d), ?_⟩
    have ru := rk_univ (hF y)
    have key : ∀ w, z ⬝ᵥ co w = z ⬝ᵥ v y d / g (hom (F y) d) * g w := fun w => by
      have hw : w ∈ Submodule.span ℝ (hom (F y) '' Set.univ) := by rw [Set.image_univ, span_of_affine (F y) (hF y).1]; trivial
      obtain ⟨a, u, hu, rfl⟩ := dec (x := hom (F y)) (R := Z) (F := Set.univ) (Set.subset_univ _) (by rw [ru, hr y]) (ψ := g) g1 (j := d) trivial gd.ne' w hw
      have gu : g u = 0 := zero_span (Z := Z) g1 u hu
      have zu : fN z u = 0 := zero_span (Z := Z) (fun b hb => hz b hb) u hu
      rw [← fN_app, map_add, zu, map_add, gu, add_zero, add_zero, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fN_app]
      have := gd.ne'
      field_simp
      rfl
    funext i
    have h1 := key ((Pi.single i 1 : EV (n + 2)) 0, fun k => (Pi.single i 1 : EV (n + 2)) k.succ)
    rw [← gv_dot g ((Pi.single i 1 : EV (n + 2)) 0, fun k => (Pi.single i 1 : EV (n + 2)) k.succ), co_sur, dotProduct_single, dotProduct_single, mul_one, mul_one] at h1
    exact h1
  have val : fN (N y) (hom (F y) i) = c * g (hom (F y) i) := by
    show N y ⬝ᵥ co _ = _
    rw [show N y = c • gv g from hc, smul_dotProduct, gv_dot, smul_eq_mul]
  rw [val]
  by_cases hi : i ∈ Z
  · rw [g1 i hi, mul_zero]; exact ⟨le_rfl, iff_of_true rfl hi⟩
  · exact ⟨(mul_pos c0 (g2 i hi)).le, iff_of_false (mul_pos c0 (g2 i hi)).ne' hi⟩

end

end PT4.Fdm

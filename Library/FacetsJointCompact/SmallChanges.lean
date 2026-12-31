/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.GrowStep
public import Library.FacetsJointCompact.ClosedSet
public import Library.TwoFacetsJoint.If
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.MarkedFacesJoint.OnePolytope

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S any set, F any class `FunCls`.

Small changes of the vertices of a family.
The form of the facet Z is nF(u) = the sum of the forms det(u_c1, .., u_c4, .) with the sign of the value at one vertex that is not in Z. Its value at a vertex outside of Z is a polynomial in u and is > 0 at x(y); on Z it is 0 because the rank is at most 4. The sum of the squares of the determinants is > 0. `Nr.pos` gives d = 1/(1 + N), N from `big`. Then the table lemma gives the polytope with this table.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Nr, pos, pol_tab, fam_near : Small changes of the vertices of a family. S any set, F any class `FunCls`.
* nF_cls : The forms nF are in the class
-/

/-! # Facets joint compact: small changes

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Fdm

open PT4Fin (Eh hom)

section nr

variable {S A : Type} (F : Set (S → ℝ)) (x : S → A → EV 5)

/-- Q(y, u) changes by at most C(y) e when the vertices u are at most e from x(y); C and Q(y, x(y)) are in the class -/
def Nr (Q : S → (A → EV 5) → ℝ) : Prop :=
  ∃ C ∈ F, (fun y => Q y (x y)) ∈ F ∧ (∀ y, |Q y (x y)| ≤ C y) ∧ ∀ (y : S) (e : ℝ) (u : A → EV 5), 0 ≤ e → e ≤ 1 → (∀ v a, |u v a - x y v a| ≤ e) → |Q y u - Q y (x y)| ≤ C y * e

variable {F x} (hF : FunCls F)

include hF

theorem Nr.con {f : S → ℝ} (hf : f ∈ F) : Nr F x fun y _ => f y :=
  ⟨fun y => 1 + f y * f y, hF.add _ (cls_one hF) _ (hF.mul _ hf _ hf), hf, fun y => abs_le.2 ⟨by nlinarith [sq_nonneg (f y + 1)], by nlinarith [sq_nonneg (f y - 1)]⟩,
    fun y e u e0 _ _ => by simp only [sub_self, abs_zero]; exact mul_nonneg (by nlinarith [mul_self_nonneg (f y)]) e0⟩

theorem Nr.co (xr : ∀ v, CV F fun y => x y v) (v : A) (a : Fin 5) : Nr F x fun _ u => u v a :=
  ⟨fun y => 1 + x y v a * x y v a, hF.add _ (cls_one hF) _ (hF.mul _ (xr v a) _ (xr v a)), xr v a, fun y => abs_le.2 ⟨by nlinarith [sq_nonneg (x y v a + 1)], by nlinarith [sq_nonneg (x y v a - 1)]⟩,
    fun y e u e0 _ h => (h v a).trans (by nlinarith [mul_self_nonneg (x y v a), mul_nonneg (mul_self_nonneg (x y v a)) e0])⟩

theorem Nr.add {Q R : S → (A → EV 5) → ℝ} (h : Nr F x Q) (h' : Nr F x R) : Nr F x fun y u => Q y u + R y u := by
  obtain ⟨C, c1, c2, c3, c4⟩ := h
  obtain ⟨D, d1, d2, d3, d4⟩ := h'
  refine ⟨fun y => C y + D y, hF.add _ c1 _ d1, hF.add _ c2 _ d2, fun y => (abs_add_le _ _).trans (add_le_add (c3 y) (d3 y)), fun y e u e0 e1 h => ?_⟩
  have a := c4 y e u e0 e1 h; have b := d4 y e u e0 e1 h
  calc _ = |(Q y u - Q y (x y)) + (R y u - R y (x y))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith [add_le_add a b, add_mul (C y) (D y) e]

theorem Nr.mul {Q R : S → (A → EV 5) → ℝ} (h : Nr F x Q) (h' : Nr F x R) : Nr F x fun y u => Q y u * R y u := by
  obtain ⟨C, c1, c2, c3, c4⟩ := h
  obtain ⟨D, d1, d2, d3, d4⟩ := h'
  have C0 : ∀ y, 0 ≤ C y := fun y => (abs_nonneg _).trans (c3 y)
  have D0 : ∀ y, 0 ≤ D y := fun y => (abs_nonneg _).trans (d3 y)
  refine ⟨fun y => 3 * (C y * D y), hF.mul _ (by simpa using cls_nat hF 3) _ (hF.mul _ c1 _ d1), hF.mul _ c2 _ d2, fun y => ?_, fun y e u e0 e1 h => ?_⟩
  · rw [abs_mul]; have := mul_le_mul (c3 y) (d3 y) (abs_nonneg _) (C0 y); nlinarith [mul_nonneg (C0 y) (D0 y)]
  have a := c4 y e u e0 e1 h; have b := d4 y e u e0 e1 h
  have k : |Q y u| ≤ 2 * C y := by
    have := abs_add_le (Q y u - Q y (x y)) (Q y (x y))
    rw [sub_add_cancel] at this
    nlinarith [c3 y, C0 y]
  calc _ = |Q y u * (R y u - R y (x y)) + R y (x y) * (Q y u - Q y (x y))| := by ring_nf
    _ ≤ |Q y u * (R y u - R y (x y))| + |R y (x y) * (Q y u - Q y (x y))| := abs_add_le _ _
    _ ≤ (2 * C y) * (D y * e) + D y * (C y * e) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul k b (abs_nonneg _) (by linarith [C0 y])) (mul_le_mul (d3 y) a (abs_nonneg _) (D0 y))
    _ = _ := by ring

theorem Nr.sum {ι : Type} (t : Finset ι) {Q : ι → S → (A → EV 5) → ℝ} (h : ∀ i, Nr F x (Q i)) : Nr F x fun y u => ∑ i ∈ t, Q i y u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Nr.con hF (cls_zero hF)
  | insert i t hi ih => simp only [Finset.sum_insert hi]; exact Nr.add hF (h i) ih

theorem Nr.prod {ι : Type} (t : Finset ι) {Q : ι → S → (A → EV 5) → ℝ} (h : ∀ i, Nr F x (Q i)) : Nr F x fun y u => ∏ i ∈ t, Q i y u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Nr.con hF (cls_one hF)
  | insert i t hi ih => simp only [Finset.prod_insert hi]; exact Nr.mul hF (h i) ih

theorem Nr.det {Q : Fin 5 → Fin 5 → S → (A → EV 5) → ℝ} (h : ∀ i j, Nr F x (Q i j)) : Nr F x fun y u => Matrix.det (fun i j => Q i j y u : Matrix (Fin 5) (Fin 5) ℝ) := by
  have e : (fun (y : S) (u : A → EV 5) => Matrix.det (fun i j => Q i j y u : Matrix (Fin 5) (Fin 5) ℝ)) = fun y u => ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Q (σ i) i y u := funext fun y => funext fun u => Matrix.det_apply' _
  rw [e]
  exact Nr.sum hF _ fun σ => Nr.mul hF (Nr.con hF (cls_nat hF _)) (Nr.prod hF _ fun i => h _ _)

/-- finitely many conditions Q > 0 stay true near x, with a distance in the class -/
theorem Nr.pos {ι : Type} [Finite ι] {Q : ι → S → (A → EV 5) → ℝ} (h : ∀ i, Nr F x (Q i)) (p : ∀ i y, 0 < Q i y (x y)) :
    ∃ δ ∈ F, (∀ y, 0 < δ y) ∧ ∀ y (u : A → EV 5), (∀ v a, |u v a - x y v a| ≤ δ y) → ∀ i, 0 < Q i y u := by
  choose C c1 c2 c3 c4 using h
  obtain ⟨N, NF, N0, hN⟩ := big hF (a := fun y i => -C i y) (b := fun y i => Q i y (x y)) (fun i => cls_neg hF (c1 i)) c2 fun y i => p i y
  have n1 : ∀ y, 0 < 1 + N y := fun y => by linarith [N0 y]
  refine ⟨fun y => (1 + N y)⁻¹, hF.inv _ (hF.add _ (cls_one hF) _ NF) fun y => (n1 y).ne', fun y => inv_pos.2 (n1 y), fun y u hu i => ?_⟩
  have a := c4 i y _ u (inv_pos.2 (n1 y)).le (inv_le_one_of_one_le₀ (by linarith [N0 y])) hu
  have b := (abs_le.1 a).1
  have d : C i y * (1 + N y)⁻¹ < Q i y (x y) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (n1 y)]; nlinarith [hN y i, p i y]
  linarith

omit hF in
theorem nF_eq {V : Type} [Finite V] (u : V → EV 5) (Z : Set V) (d v : V) [Fintype (Fin 4 → Z)] :
    nF u Z d ⬝ᵥ u v = ∑ c : Fin 4 → Z, Matrix.det (fun i j => (Fin.snoc (fun k => u (c k)) (u d) : Fin 5 → EV 5) i j : Matrix (Fin 5) (Fin 5) ℝ) * Matrix.det (fun i j => (Fin.snoc (fun k => u (c k)) (u v) : Fin 5 → EV 5) i j : Matrix (Fin 5) (Fin 5) ℝ) := by
  rw [nF_dot]
  exact Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (aF_dot _ _) (aF_dot _ _)

theorem Nr.snoc (xr : ∀ v, CV F fun y => x y v) (c : Fin 4 → A) (d : A) : Nr F x fun _ u => Matrix.det (fun i j => (Fin.snoc (fun k => u (c k)) (u d) : Fin 5 → EV 5) i j : Matrix (Fin 5) (Fin 5) ℝ) := by
  refine Nr.det hF (Q := fun i j _ u => (Fin.snoc (fun k => u (c k)) (u d) : Fin 5 → EV 5) i j) fun i j => ?_
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.snoc_last]; exact Nr.co hF xr _ _
  · simp only [Fin.snoc_castSucc]; exact Nr.co hF xr _ _

theorem Nr.nF [Finite A] (xr : ∀ v, CV F fun y => x y v) (Z : Set A) (d v : A) : Nr F x fun _ u => PT4.Jc.nF u Z d ⬝ᵥ u v := by
  classical
  have : Fintype (Fin 4 → Z) := Fintype.ofFinite _
  simp only [nF_eq]
  exact Nr.sum hF _ fun c => Nr.mul hF (Nr.snoc hF xr _ _) (Nr.snoc hF xr _ _)

/-- the forms nF are in the class -/
theorem nF_cls [Finite A] (xr : ∀ v, CV F fun y => x y v) (Z : Set A) (d : A) : CV F fun y => PT4.Jc.nF (x y) Z d := fun a => by
  classical
  have : Fintype (Fin 4 → Z) := Fintype.ofFinite _
  have ar : ∀ c : Fin 4 → Z, CV F fun y => aF fun k => x y (c k) := fun c i => by
    show (fun y => Matrix.det (fun i' j => (Fin.snoc (fun k => x y (c k)) (Pi.single i 1) : Fin 5 → EV 5) i' j : Matrix (Fin 5) (Fin 5) ℝ)) ∈ F
    refine cls_det hF fun i' j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) i'
    · simp only [Fin.snoc_last, Pi.single_apply]; split_ifs; exacts [cls_one hF, cls_zero hF]
    · simp only [Fin.snoc_castSucc]; exact xr _ j
  have e : (fun y => PT4.Jc.nF (x y) Z d a) = fun y => ∑ c : Fin 4 → Z, ((aF fun k => x y (c k)) ⬝ᵥ x y d) * (aF fun k => x y (c k)) a := by
    funext y; simp only [PT4.Jc.nF]; rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  rw [e]
  exact PT4.Jl.cls_sum hF _ _ fun c _ => hF.mul _ ((ar c).dot hF (xr d)) _ (ar c a)

end nr

section

variable {A Φ : Type} [Fintype A] [Fintype Φ] {x : A → EV 5} {l : Φ → EV 5} {Z : Φ → A → Prop}

theorem pol_ext (P : Pol x l) (H : PU6.HPoly x) (tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) (B : Set A) : Ext x B ↔ ∃ f, B = {v | Z f v} := by
  have E : ∀ f, Ext x {v | Z f v} := fun f => by
    have := Ext.of_extreme H (φ := vd (l f)) (fun h => by
      obtain ⟨i, hi⟩ := P.nz f
      have := congrArg (fun φ : Dual ℝ (EV 5) => φ (x i)) h
      simp only [vd_apply, LinearMap.zero_apply] at this
      rw [this] at hi; exact lt_irrefl _ hi) (fun u => by rw [vd_apply]; exact P.nn f u) fun D hD => by
        obtain ⟨c, hc⟩ := P.kf f (dv D) fun v hv => by rw [dv_dot]; exact hD v hv
        exact ⟨c, LinearMap.ext fun z => by rw [← dv_dot, hc]; rw [smul_dotProduct]; rfl⟩
    convert this using 1
    ext v; exact (tab f v).symm
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ => hf ▸ E f⟩
  obtain ⟨⟨φ, p1, rfl⟩, h2, h3⟩ := h
  obtain ⟨c, c0, hc⟩ := pol_dual P (y := dv φ) fun v => by rw [dv_dot]; exact p1 v
  obtain ⟨u, hu⟩ : ∃ u, φ (x u) ≠ 0 := by by_contra k; push Not at k; exact h2 (Set.eq_univ_of_forall k)
  have val : ∀ v, φ (x v) = ∑ f, c f * (l f ⬝ᵥ x v) := fun v => by rw [← dv_dot, hc, sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by rw [smul_dotProduct, smul_eq_mul]
  obtain ⟨f, hf⟩ : ∃ f, c f * (l f ⬝ᵥ x u) ≠ 0 := by by_contra k; push Not at k; exact hu (by rw [val]; exact Finset.sum_eq_zero fun f _ => k f)
  have cf : c f ≠ 0 := fun k => hf (by rw [k, zero_mul])
  have sub : ∀ v, φ (x v) = 0 → l f ⬝ᵥ x v = 0 := fun v hv => by
    rw [val] at hv
    have := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (P.nn f v)).1 hv f (Finset.mem_univ f)
    exact (mul_eq_zero.1 this).resolve_left cf
  refine ⟨f, Set.ext fun v => ⟨fun h => (tab f v).1 (sub v h), fun h => ?_⟩⟩
  exact h3 (vd (l f)) (fun u => P.nn f u) (fun u hu => sub u hu) ⟨u, fun k => hf (by rw [show l f ⬝ᵥ x u = 0 from k, mul_zero])⟩ v ((tab f v).2 h)

/-- another list of vertices with the same signs, in lists of rank at most 4, all of rank 5: the same type -/
theorem pol_tab (P : Pol x l) (tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) (d : Φ → A) {x' : A → EV 5} (m1 : ∀ f v, ¬ Z f v → 0 < nF x' {v | Z f v} (d f) ⬝ᵥ x' v)
    (m2 : 0 < ∑ b : Fin 5 → A, (Matrix.det (fun i j => x' (b i) j : Matrix (Fin 5) (Fin 5) ℝ)) * Matrix.det (fun i j => x' (b i) j : Matrix (Fin 5) (Fin 5) ℝ))
    (low : ∀ f, ∃ B : Submodule ℝ (EV 5), (∀ v, Z f v → x' v ∈ B) ∧ finrank ℝ B ≤ 4) :
    Pol x' (fun f => nF x' {v | Z f v} (d f)) ∧ ∀ f v, nF x' {v | Z f v} (d f) ⬝ᵥ x' v = 0 ↔ Z f v := by
  classical
  have val : ∀ f v, 0 ≤ nF x' {v | Z f v} (d f) ⬝ᵥ x' v ∧ (nF x' {v | Z f v} (d f) ⬝ᵥ x' v = 0 ↔ Z f v) := fun f v => by
    by_cases q : Z f v
    · obtain ⟨A, a1, a2⟩ := low f
      have := nF_low (Z := {v | Z f v}) a1 a2 (d f) (v := v) q
      exact ⟨this.ge, iff_of_true this q⟩
    · exact ⟨(m1 f v q).le, iff_of_false (m1 f v q).ne' q⟩
  have rk5 : finrank ℝ (Submodule.span ℝ (Set.range x')) = 4 + 1 := by
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero m2.ne'
    have hb' : Matrix.det (fun i j => x' (b i) j : Matrix (Fin 5) (Fin 5) ℝ) ≠ 0 := fun k => hb (by rw [k]; simp)
    have li : LinearIndependent ℝ fun i => x' (b i) := Matrix.linearIndependent_rows_of_det_ne_zero (A := fun i j => x' (b i) j) hb'
    have a1 := finrank_span_eq_card li
    have a2 : finrank ℝ (Submodule.span ℝ (Set.range fun i => x' (b i))) ≤ finrank ℝ (Submodule.span ℝ (Set.range x')) := Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩))
    have a3 := Submodule.finrank_le (Submodule.span ℝ (Set.range x'))
    rw [finrank_fin_fun] at a3
    rw [a1, Fintype.card_fin] at a2; omega
  obtain ⟨w, C⟩ := Pol.cht P
  have h1 : PU6.IsPolytope w := P.dc.poly C
  obtain ⟨T, c, h2⟩ := C
  have h3 : ∀ B, PT4Fin.IsFacet w B ↔ ∃ f, B = {v | Z f v} := fun B => (ext_x h2 B).trans (pol_ext P (hpoly_x h1 h2) tab B)
  choose fn hfn using fun G : PT4.GConv.Fac w => (h3 G.1).1 G.2
  obtain ⟨w', Ψ, c', b1, -, b3, b4, b5, -⟩ := tableLemma 4 _ w h1 (EV 5) x' (fun G => vd (nF x' {v | Z (fn G) v} (d (fn G)))) rk5 fun G v => by
    rw [vd_apply]
    refine ⟨(val (fn G) v).1, (val (fn G) v).2.trans ?_⟩
    rw [hfn G]; exact Iff.rfl
  let T' : Eh 4 ≃ₗ[ℝ] EV 5 := LinearMap.linearEquivOfInjective Ψ b3 (by rw [PT4Fin.finrank_Eh, finrank_fin_fun])
  have h2' : ∀ v, 0 < c' v ∧ T' (hom w' v) = c' v • x' v := b4
  have h3' : ∀ B, PT4Fin.IsFacet w' B ↔ ∃ f, B = {v | Z f v} := fun B => (b5 B).trans ⟨?_, ?_⟩
  · refine ⟨pol_of (hpoly_x b1 h2') _ (fun f => {v | Z f v}) (fun f v => (val f v).1) (fun f v => (val f v).2) (fun f => (ext_x h2' _).1 ((h3' _).2 ⟨f, rfl⟩)) (fun f f' k => ?_) fun B hB => ?_, fun f v => (val f v).2⟩
    · exact sub_eq P (f := f') (g := f) fun v hv => (tab f v).2 (by
        have : v ∈ {v | Z f' v} := (tab f' v).1 hv
        rw [← show {v | Z f v} = {v | Z f' v} from k] at this; exact this)
    · obtain ⟨f, hf⟩ := (h3' B).1 ((ext_x h2' B).2 hB); exact ⟨f, hf.symm⟩
  · rintro ⟨G, rfl⟩; exact ⟨fn G, Set.ext fun v => (val (fn G) v).2⟩
  · rintro ⟨f, rfl⟩
    refine ⟨⟨_, (h3 _).2 ⟨f, rfl⟩⟩, ?_⟩
    set G : PT4.GConv.Fac w := ⟨_, (h3 _).2 ⟨f, rfl⟩⟩
    have : {v | Z f v} = {v | Z (fn G) v} := hfn G
    rw [this]; exact Set.ext fun v => (val (fn G) v).2.symm

end

/-- **SMALL CHANGES OF THE VERTICES, IN A CLASS.** A family x with one table; the lists u that agree with x at the marked vertices and are near x have the table, if each facet has rank at most 4 for each such list -/
theorem fam_near {S : Type} [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {A Φ : Type} [Fintype A] [Fintype Φ] {x : S → A → EV 5} {l : S → Φ → EV 5} {Z : Φ → A → Prop} (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ Z f v) (xr : ∀ v, CV F fun y => x y v)
    (mk : A → Prop) (low : ∀ y (u : A → EV 5), (∀ v, mk v → u v = x y v) → ∀ f, ∃ B : Submodule ℝ (EV 5), (∀ v, Z f v → u v ∈ B) ∧ finrank ℝ B ≤ 4) :
    ∃ (d : Φ → A) (δ : S → ℝ), δ ∈ F ∧ (∀ y, 0 < δ y) ∧ ∀ y (u : A → EV 5), (∀ v, mk v → u v = x y v) → (∀ v a, |u v a - x y v a| ≤ δ y) →
      Pol u (fun f => nF u {v | Z f v} (d f)) ∧ ∀ f v, nF u {v | Z f v} (d f) ⬝ᵥ u v = 0 ↔ Z f v := by
  classical
  let y0 : S := Classical.arbitrary S
  have ex : ∀ f, ∃ d, ¬ Z f d := fun f => by
    obtain ⟨i, hi⟩ := (P y0).nz f; exact ⟨i, fun h => hi.ne' ((tab y0 f i).2 h)⟩
  choose d hd using ex
  let Q : ({p : Φ × A // ¬ Z p.1 p.2} ⊕ Unit) → S → (A → EV 5) → ℝ := Sum.elim (fun p _ u => nF u {v | Z p.1.1 v} (d p.1.1) ⬝ᵥ u p.1.2)
    fun _ _ u => ∑ b : Fin 5 → A, (Matrix.det (fun i j => u (b i) j : Matrix (Fin 5) (Fin 5) ℝ)) * Matrix.det (fun i j => u (b i) j : Matrix (Fin 5) (Fin 5) ℝ)
  have hp : ∀ y, PU6.HPoly (x y) := fun y => by
    obtain ⟨w, C⟩ := Pol.cht (P y)
    have h1 : PU6.IsPolytope w := (P y).dc.poly C
    obtain ⟨T, c, h2⟩ := C
    exact hpoly_x h1 h2
  obtain ⟨δ, δF, δ0, hδ⟩ := Nr.pos hF (Q := Q) (x := x) (by
    rintro (p | p)
    · exact Nr.nF hF xr _ _ _
    · have dt : ∀ b : Fin 5 → A, Nr F x fun _ u => Matrix.det (fun i j => u (b i) j : Matrix (Fin 5) (Fin 5) ℝ) := fun b => Nr.det hF (Q := fun i j _ u => u (b i) j) fun i j => Nr.co hF xr _ _
      exact Nr.sum hF _ fun b => Nr.mul hF (dt b) (dt b)) (by
    rintro (p | p) y
    · have := nF_val (hp y) ((pol_ext (P y) (hp y) (tab y) _).2 ⟨p.1.1, rfl⟩) (hd p.1.1) p.1.2
      exact lt_of_le_of_ne this.1 fun k => p.2 (this.2.1 k.symm)
    · obtain ⟨b, hb⟩ := tm_eq (hp y).span
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨b, Finset.mem_univ _, mul_self_pos.2 hb⟩)
  exact ⟨d, δ, δF, δ0, fun y u h1 h2 => pol_tab (P y) (tab y) d (fun f v q => hδ y u h2 (.inl ⟨(f, v), q⟩)) (hδ y u h2 (.inr ())) (low y u h1)⟩

end PT4.Jp

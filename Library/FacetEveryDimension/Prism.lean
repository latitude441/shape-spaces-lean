/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.PrismFlag
public import Library.FacetEveryType.Alg
public import Library.Restrict.Slack
public import Library.FacetGeneric.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`prism : Prism`: for D >= 2 and polytopes F_1, .., F_k in R^D, k >= 1, with algebraic coordinates and the same faces, there is one type `Comb` and for each j forms with algebraic coefficients and corners that have its table `Rlz`; the bottom facet is F_j.

The prism in every dimension.
For each facet g of F_j take a form n_g with algebraic coefficients, >= 0 on F_j and 0 exactly on g (`alg_facet_form`). For a face tau let al_tau be the sum of the n_g over the facets g that contain tau. It is 0 at a vertex b exactly if b lies in all these facets, that is in tau (`fac_sep`). For a facet g al_g = n_g, so { al >= 0 } is the cone over F_j (`fac_genB`). The flags and their names come from F_1 (`flag_pos`, `flag_comb`); the faces and their ranks are the same for all j (`rk_eqB`). `Gm.real` gives the table for all small eps; take one rational eps for all j.

Notes on the statements. No hypothesis is left. No nearness, no table, no cited theorem. The F_j may be equal.

=== STATEMENTS
* rk_sameB : The same faces have the same ranks
* hom_genB : a vector on which all valid forms are >= 0 is a sum of vertices
* fac_genB : The facet forms bound the cone
-/

/-! # Facet every dimension: prism

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.Prm

open PT4Fin

open PT4.GConv PT4.Mk

open PT4.Pa (RA raI ra_rat)

open PU6 (IsPolytope IsFace IsCombIso)

/-- a large multiple -/
theorem bigMB {ι : Type} [Finite ι] (b : ι → ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, 0 ≤ b i + M := by
  have := Fintype.ofFinite ι
  refine ⟨∑ i, |b i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h : |b i| ≤ ∑ i, |b i| := this
  linarith [neg_abs_le (b i)]

/-- the same faces have the same ranks -/
theorem rk_sameB {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x y : V → E} (hs : ∀ Z, Vf x Z ↔ Vf y Z) (h0 : Vf x ∅) :
    ∀ (n : ℕ) (Z : Set V), rk x Z = n → Vf x Z → n ≤ rk y Z := by
  intro n
  induction n with
  | zero => intro Z _ _; exact Nat.zero_le _
  | succ n ih =>
    intro Z hn hZ
    have ne : ∅ ⊂ Z := lt_of_le_of_ne (Set.empty_subset _) fun k => by rw [← k, rk_empty] at hn; omega
    obtain ⟨H, -, h1, h2, h3⟩ := coatom hZ _ ∅ rfl h0 ne
    have a1 := ih H (by omega) h1
    have a2 := face_rk_lt ((hs H).1 h1) h2
    omega

theorem rk_eqB {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x y : V → E} (hs : ∀ Z, Vf x Z ↔ Vf y Z) (h0 : Vf x ∅) {Z : Set V} (hZ : Vf x Z) : rk y Z = rk x Z :=
  le_antisymm (rk_sameB (fun Z => (hs Z).symm) ((hs _).1 h0) _ Z rfl ((hs _).1 hZ)) (rk_sameB hs h0 _ Z rfl hZ)

section

variable {V : Type} [Fintype V] {D : ℕ} {v : V → Fin D → ℝ} (hv : IsPolytope v)

include hv

theorem hom_spB (Df : Dual ℝ (Eh D)) (h : ∀ b, Df (hom v b) = 0) : Df = 0 := by
  have hs := span_of_affine v hv.1
  refine LinearMap.ext fun w => ?_
  have : w ∈ Submodule.span ℝ (Set.range fun i => ((1, v i) : Eh D)) := by rw [hs]; trivial
  have le : Submodule.span ℝ (Set.range fun i => ((1, v i) : Eh D)) ≤ LinearMap.ker Df := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact le this

/-- a vector on which all valid forms are >= 0 is a sum of vertices -/
theorem hom_genB {w : Eh D} (h : ∀ Df : Dual ℝ (Eh D), (∀ b, 0 ≤ Df (hom v b)) → 0 ≤ Df w) : ∃ c : V → ℝ, (∀ b, 0 ≤ c b) ∧ w = ∑ b, c b • hom v b := by
  classical
  have w0 : 0 ≤ w.1 := h (LinearMap.fst ℝ ℝ (Fin D → ℝ)) fun b => zero_le_one
  rcases w0.eq_or_lt with k | k
  · have key : ∀ Df : Dual ℝ (Eh D), 0 ≤ Df w := fun Df => by
      obtain ⟨M, M0, hM⟩ := bigMB fun b => Df (hom v b)
      have := h (Df + M • LinearMap.fst ℝ ℝ (Fin D → ℝ)) fun b => by
        have := hM b
        rw [LinearMap.add_apply, LinearMap.smul_apply, show (LinearMap.fst ℝ ℝ (Fin D → ℝ)) (hom v b) = 1 from rfl, smul_eq_mul, mul_one]; exact this
      simpa [← k] using this
    have : w = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ w).1 fun Df => le_antisymm (by have := key (-Df); rw [LinearMap.neg_apply] at this; linarith) (key Df)
    exact ⟨0, fun _ => le_rfl, by simp [this]⟩
  · have hp : w = w.1 • ((1, w.1⁻¹ • w.2) : Eh D) := Prod.ext (by simp) (by simp [smul_smul, mul_inv_cancel₀ k.ne'])
    have h1 := mem_hull v (w.1⁻¹ • w.2) fun g hg => by
      have := h g hg
      rw [hp, map_smul, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_right this k
    have h2 : convexHull ℝ (Set.range v) ⊆ {p | ∃ c : V → ℝ, (∀ b, 0 ≤ c b) ∧ ((1, p) : Eh D) = ∑ b, c b • hom v b} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨b, rfl⟩
        refine ⟨Pi.single b 1, fun b' => ?_, ?_⟩
        · by_cases q : b' = b
          · subst q; rw [Pi.single_eq_same]; exact zero_le_one
          · rw [Pi.single_eq_of_ne q]
        · rw [Finset.sum_eq_single b (fun b' _ q => by rw [Pi.single_eq_of_ne q, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
      · rintro p ⟨c, c0, hc⟩ p' ⟨c', c0', hc'⟩ s t s0 t0 st
        refine ⟨fun b => s * c b + t * c' b, fun b => add_nonneg (mul_nonneg s0 (c0 b)) (mul_nonneg t0 (c0' b)), ?_⟩
        have e : ((1, s • p + t • p') : Eh D) = s • ((1, p) : Eh D) + t • ((1, p') : Eh D) := Prod.ext (by simp [st]) (by simp)
        rw [e, hc, hc', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [add_smul, smul_smul, smul_smul]
    obtain ⟨c, c0, hc⟩ := h2 h1
    refine ⟨fun b => w.1 * c b, fun b => mul_nonneg k.le (c0 b), ?_⟩
    conv_lhs => rw [hp, hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]

/-- the facet forms bound the cone -/
theorem fac_genB {w : Eh D} (h : ∀ Z, Vf (hom v) Z → rk (hom v) Z = D → ∃ n : Dual ℝ (Eh D), (∀ b, 0 ≤ n (hom v b) ∧ (n (hom v b) = 0 ↔ b ∈ Z)) ∧ 0 ≤ n w) : ∃ c : V → ℝ, (∀ b, 0 ≤ c b) ∧ w = ∑ b, c b • hom v b := by
  have ru := rk_univ hv
  refine hom_genB hv fun Df hDf => ?_
  have hw : w ∈ Submodule.span ℝ (hom v '' Set.univ) := by rw [Set.image_univ, span_of_affine v hv.1]; trivial
  refine gen_rel hw (fun f f0 hf => ?_) Df fun b _ => hDf b
  have e : {i | i ∈ Set.univ ∧ f (hom v i) = 0} = {i | f (hom v i) = 0} := by ext; simp
  rw [e, ru] at hf
  set Z := {i | f (hom v i) = 0} with hZ
  have vZ : Vf (hom v) Z := vf_of_nonneg f fun i => f0 i trivial
  obtain ⟨n, hn, nw⟩ := h Z vZ (by omega)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Z := by
    by_contra k; push Not at k
    rw [Set.eq_univ_of_forall k, ru] at hf; omega
  have nj : 0 < n (hom v j) := lt_of_le_of_ne (hn j).1 fun q => hj ((hn j).2.1 q.symm)
  obtain ⟨a, u, hu, rfl⟩ := dec (x := hom v) (R := Z) (F := Set.univ) (Set.subset_univ _) (by rw [ru]; omega) (ψ := n) (fun i hi => (hn i).2.2 hi) (j := j) trivial nj.ne' w hw
  have fu : f u = 0 := zero_span (Z := Z) (fun i hi => hi) u hu
  have nu : n u = 0 := zero_span (Z := Z) (fun i hi => (hn i).2.2 hi) u hu
  rw [map_add, nu, add_zero, map_smul, smul_eq_mul] at nw
  rw [map_add, fu, add_zero, map_smul, smul_eq_mul]
  exact mul_nonneg (nonneg_of_mul_nonneg_left nw nj) (f0 j trivial)

end

end PT4.Dm.Prm

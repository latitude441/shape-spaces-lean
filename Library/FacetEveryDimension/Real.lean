/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Glue
public import Library.Polar.SpaceDc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

(3.2): the lock at the corner v gives a state J v and a linear bijection Ps_v; a form with the zeros of a second facet p is a positive multiple of p after Ps_v (`second1`); (frame) at an edge gives J v = J v' and Ps_v = a Ps_v'; the graph is connected; the vertices f_b are common zeros of the A_p, so they follow (`fk`), with a positive factor. (Pol.dc) The missing half of the symmetric form is Farkas: a form >= 0 on all rays is a combination of the facet forms with factors >= 0.

Notes on the statements. `Serves D` is the word; for D = 3 it is `PT4.Fb.Serves` by rfl. All realizations, any names, no nearness. No cited theorem.

=== STATEMENTS
* dist_core : THE GLUEING THEOREM IN EVERY DIMENSION: cones with `Geo`, a host at each corner, and the lock of the hosts give `Serves D`. Every realization of the glued polytope is a linear image of one of the glued cones, and glued cones of different states are not equivalent with names (`dist_core`).
* dc, cht : a cone with both descriptions in the words, and points of R^(D+1) for it.
* Lk1, Lk : The lock of the hosts, for a list of states K' that may be longer than K at some corners.
* chart : a chart in which a given form is the first coordinate
* second1 : (5.2) a form with the zeros of a second facet, at one corner
-/

/-! # Facet every dimension: real

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Dm

open PT4Fin PT4.Sm2

open PT4.Du (Dc Eqv Cht)

/-! ## 1. From cones to polytopes -/
theorem Pol.dc {μ : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV μ} {h : φ → EV μ} (p : Pol x h) : Dc x h := by
  classical
  obtain ⟨l, hl⟩ := p.pos
  have ph : ∀ f, 0 < h f ⬝ᵥ ∑ i, x i := fun f => by
    rw [dotProduct_sum]
    obtain ⟨i, hi⟩ := p.nz f
    exact Finset.sum_pos' (fun i _ => p.nn f i) ⟨i, Finset.mem_univ i, hi⟩
  refine ⟨p.nn, p.pos, ⟨_, ph⟩, fun f => ?_, fun i => ?_, p.kf, p.kv, p.jf, p.iv, p.comp, fun g hg => ?_⟩
  · obtain ⟨i, hi⟩ := p.nz f; exact ⟨i, hi.ne'⟩
  · by_contra k; push Not at k
    obtain ⟨c, c0, hc⟩ := p.comp (-x i) fun f => by rw [dotProduct_neg, k f, neg_zero]
    have h1 := congrArg (l ⬝ᵥ ·) hc
    simp only [dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 ≤ ∑ j, c j * (l ⬝ᵥ x j) := Finset.sum_nonneg fun j _ => mul_nonneg (c0 j) (hl j).le
    linarith [hl i]
  · refine PT4.Du.farkas h (∑ i, x i) (fun f => by rw [dotProduct_comm]; exact ph f) g fun z hz => ?_
    obtain ⟨c, c0, hc⟩ := p.comp z fun f => by rw [dotProduct_comm]; exact hz f
    rw [dotProduct_comm, hc, dotProduct_sum]
    exact Finset.sum_nonneg fun i _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 i) (hg i)

/-- a chart in which a given form is the first coordinate -/
theorem chart {d : ℕ} (l : EV (d + 1)) (l0 : l ≠ 0) : ∃ T : Eh d ≃ₗ[ℝ] EV (d + 1), ∀ p, l ⬝ᵥ T p = p.1 := by
  let L : EV (d + 1) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ l
  have hL : ∀ y, L y = l ⬝ᵥ y := fun y => rfl
  have ll : l ⬝ᵥ l ≠ 0 := fun h => l0 (dotProduct_self_eq_zero.1 h)
  obtain ⟨e0, he0⟩ : ∃ e0 : EV (d + 1), L e0 = 1 := ⟨(l ⬝ᵥ l)⁻¹ • l, by rw [hL, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ll]⟩
  have hs : Function.Surjective L := fun t => ⟨t • e0, by rw [map_smul, he0, smul_eq_mul, mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hk
  let φ : LinearMap.ker L ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let Ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] EV (d + 1) := (LinearMap.toSpanSingleton ℝ (EV (d + 1)) e0).coprod ((LinearMap.ker L).subtype.comp φ.symm.toLinearMap)
  have hΨ : ∀ t u, Ψ (t, u) = t • e0 + (φ.symm u : EV (d + 1)) := fun t u => by simp [Ψ]
  have hlΨ : ∀ t u, L (Ψ (t, u)) = t := fun t u => by
    rw [hΨ, map_add, map_smul, he0, LinearMap.mem_ker.1 (φ.symm u).2]; simp
  have injΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, u⟩ h
    have ht : t = 0 := by rw [← hlΨ t u, h, map_zero]
    rw [hΨ, ht, zero_smul, zero_add] at h
    have h2 : φ.symm u = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [ht, h2]; rfl
  have hfr : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ (EV (d + 1)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun, add_comm]
  have surΨ : Function.Surjective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 injΨ
  exact ⟨LinearEquiv.ofBijective Ψ ⟨injΨ, surΨ⟩, fun p => hlΨ p.1 p.2⟩

/-- points for the rays -/
theorem Pol.cht {d : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV (d + 1)} {h : φ → EV (d + 1)} (p : Pol x h) : ∃ w : ι → Fin d → ℝ, Cht x w := by
  obtain ⟨l, hl⟩ : ∃ l : EV (d + 1), l ≠ 0 ∧ ∀ i, 0 < l ⬝ᵥ x i := by
    obtain ⟨l, hl⟩ := p.pos
    by_cases l0 : l = 0
    · subst l0
      exact ⟨Pi.single 0 1, fun k => by simpa using congrFun k 0, fun i => absurd (hl i) (by simp)⟩
    · exact ⟨l, l0, hl⟩
  obtain ⟨T, hT⟩ := chart l hl.1
  refine ⟨fun i => (l ⬝ᵥ x i)⁻¹ • (T.symm (x i)).2, T, fun i => (l ⬝ᵥ x i)⁻¹, fun i => ⟨inv_pos.2 (hl.2 i), ?_⟩⟩
  have e : hom (fun i => (l ⬝ᵥ x i)⁻¹ • (T.symm (x i)).2) i = (l ⬝ᵥ x i)⁻¹ • T.symm (x i) := by
    apply Prod.ext
    · show (1 : ℝ) = (l ⬝ᵥ x i)⁻¹ * (T.symm (x i)).1
      rw [← hT, LinearEquiv.apply_symm_apply, inv_mul_cancel₀ (hl.2 i).ne']
    · rfl
  rw [e, map_smul, LinearEquiv.apply_symm_apply]

/-! ## 2. Every realization -/
/-- (5.2) a form with the zeros of a second facet, at one corner -/
theorem second1 {μ : ℕ} {U S I : Type} [Fintype U] [Fintype S] [Fintype I] {x : U → (EV μ)} {h : (EV μ)} {p : I → (EV μ)} {s : S → (EV μ)} (R : Pol x (fct h p s)) {Zi : I → U → Prop} (tab : ∀ i u, p i ⬝ᵥ x u = 0 ↔ Zi i u) {i : I}
    {Ψ : (EV μ) ≃ₗ[ℝ] (EV μ)} {c : U → ℝ} {y : U → (EV μ)} (hy : ∀ u, 0 < c u ∧ y u = c u • Ψ (x u)) {t : (EV μ)}
    (ht : ∀ u, 0 ≤ t ⬝ᵥ y u ∧ (t ⬝ᵥ y u = 0 ↔ Zi i u)) : ∃ a : ℝ, 0 < a ∧ ∀ z, t ⬝ᵥ Ψ z = a * (p i ⬝ᵥ z) := by
  obtain ⟨g, hg⟩ := PT4.Du.adj Ψ
  obtain ⟨b, hb⟩ : ∃ b : (EV μ), ∀ z, t ⬝ᵥ Ψ z = b ⬝ᵥ z := ⟨g t, fun z => (hg t z).symm⟩
  have val : ∀ u, t ⬝ᵥ y u = c u * (b ⬝ᵥ x u) := fun u => by rw [(hy u).2, dotProduct_smul, smul_eq_mul, hb]
  obtain ⟨a, ha⟩ := R.kf (.inl (some i)) b fun u hu => by
    have h1 := (ht u).2.2 ((tab i u).1 hu)
    rw [val] at h1; exact (mul_eq_zero.1 h1).resolve_left (hy u).1.ne'
  have ha' : b = a • p i := ha
  refine ⟨a, ?_, fun z => by rw [hb, ha', smul_dotProduct, smul_eq_mul]⟩
  obtain ⟨u, hu⟩ := R.nz (.inl (some i))
  have hu' : 0 < p i ⬝ᵥ x u := hu
  have h1 : 0 < t ⬝ᵥ y u := lt_of_le_of_ne (ht u).1 fun e => hu.ne' ((tab i u).2 ((ht u).2.1 e.symm))
  rw [val, ha', smul_dotProduct, smul_eq_mul] at h1
  exact pos_of_mul_pos_left (pos_of_mul_pos_right h1 (hy u).1.le) hu'.le

/-- the lock at one corner, for the states K'; if W, only true states occur -/
def Lk1 {μ : ℕ} {K K' I U S : Type} [Fintype I] [Fintype U] [Fintype S] (κ : K → K') (a : K' → I → (EV μ)) (x : K → U → (EV μ)) (Z : Option I ⊕ S → U → Prop) (W : Prop) : Prop :=
  ∀ (y : U → (EV μ)) (t : S → (EV μ)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z (.inr σ) u)) →
    ∃ (j : K') (Ψ : (EV μ) ≃ₗ[ℝ] (EV μ)) (c : U → ℝ) (xx : U → (EV μ)) (hh : (EV μ)) (ss : S → (EV μ)), Pol xx (fct hh (a j) ss) ∧ (∀ i u, a j i ⬝ᵥ xx u = 0 ↔ Z (.inl (some i)) u) ∧
      (∀ u, 0 < c u ∧ y u = c u • Ψ (xx u)) ∧ (∀ j0, κ j0 = j → xx = x j0) ∧ (W → ∃ j0, κ j0 = j)

/-- the lock of the hosts, with more states at some corners, and the frame lemma for the states K' -/
structure Lk {μ : ℕ} {K K' P G I : Type} [Fintype I] {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] (A : K → P → (EV μ)) (r : G → I → P) (adj : G → G → Prop) (x : ∀ v, K → U v → (EV μ))
    (Z : ∀ v, Option I ⊕ S v → U v → Prop) (κ : K → K') (A' : K' → P → (EV μ)) (W : G → Prop) : Prop where
  eA : ∀ j, A' (κ j) = A j
  ne : ∃ v, W v
  frame : ∀ v v', adj v v' → ∀ j j' (Θ : (EV μ) ≃ₗ[ℝ] (EV μ)), (∀ i i', r v i = r v' i' → ∃ c : ℝ, 0 < c ∧ ∀ y, A' j' (r v i) ⬝ᵥ Θ y = c * (A' j (r v i) ⬝ᵥ y)) →
    j = j' ∧ ∃ c : ℝ, 0 < c ∧ ∀ y, Θ y = c • y
  lock : ∀ v, Lk1 κ (fun j i => A' j (r v i)) (x v) (Z v) (W v)

section

variable {D : ℕ} {K : Type} {P G B I : Type} [Fintype P] [Fintype G] [Fintype B] [Fintype I] {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]
  {A : K → P → (EV (D + 2))} {h : K → G → (EV (D + 2))} {f : K → B → (EV (D + 2))} {r : G → I → P} {p0 : P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → (EV (D + 2))} {s : ∀ v, K → S v → (EV (D + 2))} {Z : ∀ v, Option I ⊕ S v → U v → Prop} (HH : Hst A h r x s Z) (GG : Geo A h f r p0 Zf adj)
  {K' : Type} {κ : K → K'} {A' : K' → P → (EV (D + 2))} {W : G → Prop} (LL : Lk A r adj x Z κ A' W)

include HH GG LL

omit LL in
/-- (5.5) different states are not equivalent -/
theorem dist_core {j j' : K} (e : Eqv (XV f x j) (XV f x j')) : j = j' := by
  obtain ⟨Θ, c, hc⟩ := e
  obtain ⟨v, v', e⟩ := GG.edge
  refine (GG.frame v v' e j j' Θ fun i _ _ => ?_).1
  exact second1 (HH.pol v j) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v j (.inl (some i)) u) (i := i) (Ψ := Θ) (c := fun u => c (.inr ⟨v, u⟩)) (y := fun u => x v j' u) (fun u => hc (.inr ⟨v, u⟩)) fun u =>
    ⟨(HH.pol v j').nn (.inl (some i)) u, HH.tab v j' (.inl (some i)) u⟩

end

end PT4.Dm

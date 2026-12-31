/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Pol
public import Library.Polar.Gen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(hid) For a vertex u of the host let m_u = h(q) u - h(u) q; it is in Phi, so a hidden form s is >= 0 there; if s(q) = 0, s is 0 on Phi and is a multiple of h. (top) If y is 0 at all facets through w and h(y) > 0, then w - e y is in the host and is a sum of vertices on the second facets through w; only w is one, so h(y) = 0. (complete) y with all forms >= 0: if all caps are >= 0 use (k1) and the hosts, else y is in one host.

Notes on the statements. Only the type changes; the one place that uses the dimension is `fac_zero` (at least two coordinates), so D + 2. No cited theorem.

=== STATEMENTS
* HF_tab, glue_pol : Hosts that stand in the small cells of a cone, one at each corner, and the cone give one double description, with one table of zeros for all states (`glue_pol`, `HF_tab`).
* hid : a hidden facet of a host is > 0 at each point of the star above the cut.
* top : a host vertex on Phi is fixed by its second facets and its hidden facets.
* Hst : a host at each corner, without the lock.
* fac_zero : The zeros of a facet of a host span its hyperplane, so there is one
-/

/-! # Facet every dimension: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Dm

open PT4Fin PT4.Sm2

section one

variable {μ : ℕ} {I U S : Type} [Fintype I] [Fintype U] [Fintype S] {h : (EV μ)} {p : I → (EV μ)} {s : S → (EV μ)} {x : U → (EV μ)}

theorem hid (R : Pol x (fct h p s)) (hf : ∀ y, h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∀ σ, 0 ≤ s σ ⬝ᵥ y) (σ : S) {q : (EV μ)} (hq : 0 < h ⬝ᵥ q) (hp : ∀ e, 0 ≤ p e ⬝ᵥ q) : 0 < s σ ⬝ᵥ q := by
  classical
  have n1 : ∀ u, h ⬝ᵥ x u ≤ 0 := fun u => by have : 0 ≤ (-h) ⬝ᵥ x u := R.nn (.inl none) u; rw [neg_dotProduct] at this; linarith
  have n2 : ∀ e u, 0 ≤ p e ⬝ᵥ x u := fun e u => R.nn (.inl (some e)) u
  let m : U → (EV μ) := fun u => (h ⬝ᵥ q) • x u + (-(h ⬝ᵥ x u)) • q
  have mv : ∀ (z : (EV μ)) u, z ⬝ᵥ m u = (h ⬝ᵥ q) * (z ⬝ᵥ x u) + (-(h ⬝ᵥ x u)) * (z ⬝ᵥ q) := fun z u => by
    simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have mh : ∀ u, h ⬝ᵥ m u = 0 := fun u => by rw [mv]; ring
  have mp : ∀ e u, 0 ≤ p e ⬝ᵥ m u := fun e u => by
    rw [mv]; exact add_nonneg (mul_nonneg hq.le (n2 e u)) (mul_nonneg (by linarith [n1 u]) (hp e))
  obtain ⟨u0, a0, b0⟩ : ∃ u, s σ ⬝ᵥ x u = 0 ∧ h ⬝ᵥ x u < 0 := by
    by_contra hc; push Not at hc
    obtain ⟨c, hc'⟩ := R.kf (.inr σ) (-h) (fun u hu => by rw [neg_dotProduct, le_antisymm (n1 u) (hc u hu), neg_zero])
    exact absurd (R.jf (.inr σ) (.inl none) c hc') (by simp)
  have sq0 : 0 ≤ s σ ⬝ᵥ q := by
    have := hf (m u0) (mh u0) (fun e => mp e u0) σ
    rw [mv, a0, mul_zero, zero_add] at this
    exact nonneg_of_mul_nonneg_right this (by linarith)
  refine lt_of_le_of_ne sq0 fun e0 => ?_
  let M : (EV μ) := ∑ u, if s σ ⬝ᵥ x u = 0 then m u else 0
  have Mv : ∀ z : (EV μ), z ⬝ᵥ M = ∑ u, if s σ ⬝ᵥ x u = 0 then z ⬝ᵥ m u else 0 := fun z => by
    simp only [M, dotProduct_sum]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hM : h ⬝ᵥ M = 0 := by rw [Mv]; exact Finset.sum_eq_zero fun u _ => by rw [mh, ite_self]
  have sM : s σ ⬝ᵥ M = 0 := by
    rw [Mv]; refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · rw [mv, hu, ← e0]; ring
    · rfl
  have pM : ∀ e, 0 < p e ⬝ᵥ M := by
    intro e
    have nM : ∀ u ∈ Finset.univ, 0 ≤ (if s σ ⬝ᵥ x u = 0 then p e ⬝ᵥ m u else 0) := fun u _ => by split_ifs; exacts [mp e u, le_rfl]
    rw [Mv]
    refine lt_of_le_of_ne (Finset.sum_nonneg nM) fun h0 => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg nM).1 h0.symm
    obtain ⟨c, hc⟩ := R.kf (.inr σ) (p e) (fun u hu => by
      have h1 := z u (Finset.mem_univ u)
      rw [ite_eq_left (show s σ ⬝ᵥ x u = 0 from hu), mv] at h1
      have h2 := (add_eq_zero_iff_of_nonneg (mul_nonneg hq.le (n2 e u)) (mul_nonneg (by linarith [n1 u]) (hp e))).1 h1
      exact (mul_eq_zero.1 h2.1).resolve_left hq.ne')
    exact absurd (R.jf (.inr σ) (.inl (some e)) c hc) (by simp)
  obtain ⟨c, hc⟩ := R.kf (.inl none) (s σ) (fun w hw => by
    have hw' : h ⬝ᵥ x w = 0 := by have : (-h) ⬝ᵥ x w = 0 := hw; rw [neg_dotProduct] at this; linarith
    obtain ⟨ε, ε0, he⟩ := small (fun e => p e ⬝ᵥ M) (fun e => -(p e ⬝ᵥ x w)) fun e => ⟨(pM e).le, fun q => absurd q (pM e).ne'⟩
    have h1 := hf (M - ε • x w) (by rw [dotProduct_sub, dotProduct_smul, hM, hw']; simp) (fun e => by
      have := he e
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith) σ
    rw [dotProduct_sub, dotProduct_smul, sM, smul_eq_mul, zero_sub] at h1
    have h2 : 0 ≤ s σ ⬝ᵥ x w := R.nn (.inr σ) w
    have h3 := mul_nonneg ε0.le h2
    exact (mul_eq_zero.1 (by linarith : ε * (s σ ⬝ᵥ x w) = 0)).resolve_left ε0.ne')
  exact absurd (R.jf (.inl none) (.inr σ) c hc) (by simp)

theorem top (R : Pol x (fct h p s)) {w : U} (hw : h ⬝ᵥ x w = 0) (uni : ∀ u', (∀ e, p e ⬝ᵥ x w = 0 → p e ⬝ᵥ x u' = 0) → u' = w) {y : (EV μ)}
    (hy : ∀ e, p e ⬝ᵥ x w = 0 → p e ⬝ᵥ y = 0) (hs : ∀ σ, s σ ⬝ᵥ x w = 0 → s σ ⬝ᵥ y = 0) : ∃ c : ℝ, y = c • x w := by
  classical
  have key : ∀ y : (EV μ), (∀ e, p e ⬝ᵥ x w = 0 → p e ⬝ᵥ y = 0) → (∀ σ, s σ ⬝ᵥ x w = 0 → s σ ⬝ᵥ y = 0) → h ⬝ᵥ y ≤ 0 := by
    intro y hy hs
    by_contra hc
    push Not at hc
    obtain ⟨ε, ε0, he⟩ := small (κ := I ⊕ S) (Sum.elim (fun e => p e ⬝ᵥ x w) fun σ => s σ ⬝ᵥ x w) (Sum.elim (fun e => -(p e ⬝ᵥ y)) fun σ => -(s σ ⬝ᵥ y)) (by
      rintro (e | σ)
      · exact ⟨R.nn (.inl (some e)) w, fun q => by show 0 ≤ -(p e ⬝ᵥ y); rw [hy e q, neg_zero]⟩
      · exact ⟨R.nn (.inr σ) w, fun q => by show 0 ≤ -(s σ ⬝ᵥ y); rw [hs σ q, neg_zero]⟩)
    have zv : ∀ z : (EV μ), z ⬝ᵥ (x w - ε • y) = z ⬝ᵥ x w - ε * (z ⬝ᵥ y) := fun z => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    obtain ⟨c, c0, hc'⟩ := R.comp (x w - ε • y) (by
      rintro ((_ | e) | σ)
      · show 0 ≤ (-h) ⬝ᵥ _
        rw [neg_dotProduct, zv, hw]; have := mul_pos ε0 hc; linarith
      · have := he (.inl e); simp only [Sum.elim_inl] at this
        show 0 ≤ p e ⬝ᵥ _; rw [zv]; linarith
      · have := he (.inr σ); simp only [Sum.elim_inr] at this
        show 0 ≤ s σ ⬝ᵥ _; rw [zv]; linarith)
    have hz : h ⬝ᵥ (x w - ε • y) = 0 := by
      rw [hc', dotProduct_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      by_cases cu : c u = 0
      · rw [cu, zero_mul]
      · rw [uni u fun e q => ?_, hw, mul_zero]
        have h1 : p e ⬝ᵥ (x w - ε • y) = 0 := by rw [zv, q, hy e q]; ring
        rw [hc', dotProduct_sum] at h1
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 u) (R.nn (.inl (some e)) u)).1 h1 u (Finset.mem_univ u)
        rw [dotProduct_smul, smul_eq_mul] at h2
        exact (mul_eq_zero.1 h2).resolve_left cu
    rw [zv, hw] at hz
    have := mul_pos ε0 hc
    linarith
  have a := key y hy hs
  have b := key (-y) (fun e q => by rw [dotProduct_neg, hy e q, neg_zero]) (fun σ q => by rw [dotProduct_neg, hs σ q, neg_zero])
  rw [dotProduct_neg] at b
  refine R.kv w y ?_
  rintro ((_ | e) | σ) q
  · show (-h) ⬝ᵥ y = 0
    rw [neg_dotProduct]; linarith
  · exact hy e q
  · exact hs σ q

end one

section glue

variable {D : ℕ} {K : Type} {P G B I : Type} [Fintype P] [Fintype G] [Fintype B] [Fintype I]

variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

/-- a host at each corner, without the lock -/
structure Hst (A : K → P → (EV (D + 2))) (h : K → G → (EV (D + 2))) (r : G → I → P) (x : ∀ v, K → U v → (EV (D + 2))) (s : ∀ v, K → S v → (EV (D + 2))) (Z : ∀ v, Option I ⊕ S v → U v → Prop) : Prop where
  pol : ∀ v j, Pol (x v j) (fct (h j v) (fun i => A j (r v i)) (s v j))
  tab : ∀ v j g u, fct (h j v) (fun i => A j (r v i)) (s v j) g ⬝ᵥ x v j u = 0 ↔ Z v g u
  phi : ∀ v j y, h j v ⬝ᵥ y = 0 → (∀ i, 0 ≤ A j (r v i) ⬝ᵥ y) → ∀ σ, 0 ≤ s v j σ ⬝ᵥ y
  uni : ∀ v u u', Z v (.inl none) u → (∀ i, Z v (.inl (some i)) u → Z v (.inl (some i)) u') → u' = u

variable {A : K → P → (EV (D + 2))} {h : K → G → (EV (D + 2))} {f : K → B → (EV (D + 2))} {r : G → I → P} {p0 : P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → (EV (D + 2))} {s : ∀ v, K → S v → (EV (D + 2))} {Z : ∀ v, Option I ⊕ S v → U v → Prop}

/-- the vertices of the glued polytope -/
def XV (f : K → B → (EV (D + 2))) (x : ∀ v, K → U v → (EV (D + 2))) (j : K) : B ⊕ (Σ v, U v) → (EV (D + 2))
  | .inl b => f j b
  | .inr q => x q.1 j q.2

/-- its facets -/
def HF (A : K → P → (EV (D + 2))) (s : ∀ v, K → S v → (EV (D + 2))) (j : K) : P ⊕ (Σ v, S v) → (EV (D + 2))
  | .inl p => A j p
  | .inr q => s q.1 j q.2

export PT4.Pa (Tb nmF)

section

variable (HH : Hst A h r x s Z)

include HH

theorem x_ne (v j u) : x v j u ≠ 0 := by
  obtain ⟨l, hl⟩ := (HH.pol v j).pos
  intro e; have := hl u; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this

theorem x_h (v j u) : h j v ⬝ᵥ x v j u ≤ 0 := by
  have : 0 ≤ (-h j v) ⬝ᵥ x v j u := (HH.pol v j).nn (.inl none) u
  rw [neg_dotProduct] at this; linarith

theorem x_r (v j u i) : 0 ≤ A j (r v i) ⬝ᵥ x v j u := (HH.pol v j).nn (.inl (some i)) u

/-- the zeros of a facet of a host span its hyperplane, so there is one -/
theorem fac_zero (v j g) : ∃ u, fct (h j v) (fun i => A j (r v i)) (s v j) g ⬝ᵥ x v j u = 0 := by
  by_contra hc
  push Not at hc
  have R := HH.pol v j
  have ex : ∀ y : (EV (D + 2)), ∃ c : ℝ, y = c • fct (h j v) (fun i => A j (r v i)) (s v j) g := fun y => R.kf g y fun u hu => absurd hu (hc u)
  obtain ⟨a, ha⟩ := ex (Pi.single 0 1)
  obtain ⟨b, hb⟩ := ex (Pi.single 1 1)
  have a0 := congrFun ha 0; have a1 := congrFun ha 1; have b0 := congrFun hb 0; have b1 := congrFun hb 1
  simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (show (1 : Fin (D + 2)) ≠ 0 by simp), Pi.single_eq_of_ne (show (0 : Fin (D + 2)) ≠ 1 by simp)] at a0 a1 b0 b1
  rcases mul_eq_zero.1 a1.symm with q | q
  · rw [q, zero_mul] at a0; exact one_ne_zero a0
  · rw [q, mul_zero] at b1; exact one_ne_zero b1

variable (GG : Geo A h f r p0 Zf adj)

include GG

theorem x_far (v j u) : (∀ p, (∀ i, r v i ≠ p) → 0 < A j p ⬝ᵥ x v j u) ∧ ∀ v', v' ≠ v → 0 < h j v' ⬝ᵥ x v j u :=
  GG.far j v _ (x_ne HH v j u) (x_h HH v j u) (x_r HH v j u)

theorem x_A (v j u p) : 0 ≤ A j p ⬝ᵥ x v j u := by
  by_cases q : ∃ i, r v i = p
  · obtain ⟨i, rfl⟩ := q; exact x_r HH v j u i
  · push Not at q; exact ((x_far HH GG v j u).1 p q).le

omit GG in
theorem out (v j σ) {q : (EV (D + 2))} (h1 : ∀ p, 0 ≤ A j p ⬝ᵥ q) (h2 : 0 < h j v ⬝ᵥ q) : 0 < s v j σ ⬝ᵥ q :=
  hid (HH.pol v j) (HH.phi v j) σ h2 fun _ => h1 _

theorem HF_nn (j F V) : 0 ≤ HF A s j F ⬝ᵥ XV f x j V := by
  rcases F with p | ⟨v, σ⟩ <;> rcases V with b | ⟨v', u⟩
  · exact (GG.fn j p b).1
  · exact x_A HH GG v' j u p
  · exact (out HH v j σ (fun p => (GG.fn j p b).1) (GG.fh j v b)).le
  · by_cases e : v = v'
    · subst e; exact (HH.pol v j).nn (.inr σ) u
    · exact (out HH v j σ (fun p => x_A HH GG v' j u p) ((x_far HH GG v' j u).2 v e)).le

theorem HF_tab (j F V) : HF A s j F ⬝ᵥ XV f x j V = 0 ↔ Tb r Zf Z F V := by
  rcases F with p | ⟨v, σ⟩ <;> rcases V with b | ⟨v', u⟩
  · exact (GG.fn j p b).2
  · show A j p ⬝ᵥ x v' j u = 0 ↔ ∃ i, r v' i = p ∧ Z v' (.inl (some i)) u
    constructor
    · intro e
      by_contra hc
      push Not at hc
      by_cases q : ∃ i, r v' i = p
      · obtain ⟨i, rfl⟩ := q
        exact hc i rfl ((HH.tab v' j (.inl (some i)) u).1 e)
      · push Not at q; exact ((x_far HH GG v' j u).1 p q).ne' e
    · rintro ⟨i, rfl, hi⟩; exact (HH.tab v' j (.inl (some i)) u).2 hi
  · exact iff_of_false (out HH v j σ (fun p => (GG.fn j p b).1) (GG.fh j v b)).ne' id
  · show s v j σ ⬝ᵥ x v' j u = 0 ↔ ∃ u0 : U v, (⟨v', u⟩ : Σ v, U v) = ⟨v, u0⟩ ∧ Z v (.inr σ) u0
    by_cases e : v = v'
    · subst e
      constructor
      · intro q; exact ⟨u, rfl, (HH.tab v j (.inr σ) u).1 q⟩
      · rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact (HH.tab v j (.inr σ) u).2 hu
    · refine iff_of_false (out HH v j σ (fun p => x_A HH GG v' j u p) ((x_far HH GG v' j u).2 v e)).ne' ?_
      rintro ⟨u0, q, -⟩; exact e (congrArg Sigma.fst q).symm

end

section

variable (HH : Hst A h r x s Z) (GG : Geo A h f r p0 Zf adj)

include HH GG

/-- the double description of the glued polytope -/
theorem glue_pol (j : K) : Pol (XV f x j) (HF A s j) := by
  classical
  obtain ⟨l, hl⟩ := GG.ln j
  obtain ⟨v1, -, -⟩ := GG.edge
  have fne : ∀ b, f j b ≠ 0 := fun b e => by have := GG.fh j v1 b; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have lp : ∀ V, 0 < l ⬝ᵥ XV f x j V := by
    rintro (b | ⟨v, u⟩)
    · exact hl _ (fne b) fun p => (GG.fn j p b).1
    · exact hl _ (x_ne HH v j u) fun p => x_A HH GG v j u p
  -- the forms at a corner
  have live : ∀ F : P ⊕ (Σ v, S v), F = .inl p0 ∨ ∃ v g, HF A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ F = nmF r p0 v g := by
    rintro (p | ⟨v, σ⟩)
    · by_cases q : p = p0
      · exact .inl (congrArg _ q)
      · obtain ⟨v, i, rfl⟩ := GG.cov p q; exact .inr ⟨v, .inl (some i), rfl, rfl⟩
    · exact .inr ⟨v, .inr σ, rfl, rfl⟩
  have off : ∀ (F : P ⊕ (Σ v, S v)) v u, HF A s j F ⬝ᵥ x v j u = 0 → ∃ g, HF A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ F = nmF r p0 v g := by
    rintro (p | ⟨v', σ⟩) v u e
    · obtain ⟨i, rfl, -⟩ := (HF_tab HH GG j (.inl p) (.inr ⟨v, u⟩)).1 e
      exact ⟨.inl (some i), rfl, rfl⟩
    · obtain ⟨u0, q, -⟩ := (HF_tab HH GG j (.inr ⟨v', σ⟩) (.inr ⟨v, u⟩)).1 e
      obtain rfl : v = v' := congrArg Sigma.fst q
      exact ⟨.inr σ, rfl, rfl⟩
  have nz : ∀ F, ∃ V, 0 < HF A s j F ⬝ᵥ XV f x j V := by
    intro F
    rcases live F with rfl | ⟨v, g, e, -⟩
    · obtain ⟨u, -⟩ := (HH.pol v1 j).nz (.inl none)
      exact ⟨.inr ⟨v1, u⟩, (x_far HH GG v1 j u).1 p0 fun i => GG.unc v1 i⟩
    · obtain ⟨u, hu⟩ := (HH.pol v j).nz g
      exact ⟨.inr ⟨v, u⟩, by rw [e]; exact hu⟩
  refine ⟨HF_nn HH GG j, ⟨l, lp⟩, nz, ?_, ?_, ?_, ?_, ?_⟩
  · -- kv
    rintro (b | ⟨v, u⟩) y hy
    · exact GG.fk j b y fun v i hz => hy (.inl (r v i)) ((GG.fn j _ b).2.2 hz)
    · by_cases e : h j v ⬝ᵥ x v j u = 0
      · refine top (HH.pol v j) e (fun u' hu' => ?_) (fun i q => hy (.inl (r v i)) q) fun σ q => hy (.inr ⟨v, σ⟩) q
        refine HH.uni v u u' ((HH.tab v j (.inl none) u).1 (by show (-h j v) ⬝ᵥ _ = 0; rw [neg_dotProduct, e, neg_zero])) fun i hi => ?_
        exact (HH.tab v j (.inl (some i)) u').1 (hu' i ((HH.tab v j (.inl (some i)) u).2 hi))
      · refine (HH.pol v j).kv u y ?_
        rintro ((_ | i) | σ) q
        · exfalso
          have q' : (-h j v) ⬝ᵥ x v j u = 0 := q
          rw [neg_dotProduct] at q'; exact e (by linarith)
        · exact hy (.inl (r v i)) q
        · exact hy (.inr ⟨v, σ⟩) q
  · -- kf
    intro F y hy
    rcases live F with rfl | ⟨v, g, e, -⟩
    · exact GG.k0 j y fun b => hy (.inl b) ((GG.fn j p0 b).2.2 (GG.z0 b))
    · rw [e]
      exact (HH.pol v j).kf g y fun u hu => hy (.inr ⟨v, u⟩) (by rw [e]; exact hu)
  · -- iv
    intro V V' c hc
    have cp : 0 < c := by
      have := lp V'
      rw [hc, dotProduct_smul, smul_eq_mul] at this
      exact pos_of_mul_pos_left this (lp V).le
    rcases V with b | ⟨v, u⟩ <;> rcases V' with b' | ⟨v', u'⟩
    · refine congrArg _ (GG.fi b b' fun p hp => (GG.fn j p b').2.1 ?_)
      have hc' : f j b' = c • f j b := hc
      rw [hc', dotProduct_smul, (GG.fn j p b).2.2 hp, smul_zero]
    · exfalso
      have hc' : x v' j u' = c • f j b := hc
      have h1 := x_h HH v' j u'
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_pos cp (GG.fh j v' b); linarith
    · exfalso
      have hc' : f j b' = c • x v j u := hc
      have h1 := GG.fh j v b'
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
    · have hc' : x v' j u' = c • x v j u := hc
      by_cases e : v = v'
      · subst e; rw [(HH.pol v j).iv u u' c hc']
      · exfalso
        have h1 := (x_far HH GG v' j u').2 v e
        rw [hc', dotProduct_smul, smul_eq_mul] at h1
        have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
  · -- jf
    intro F F' c hc
    rcases live F with rfl | ⟨v, g, e, e'⟩
    · rcases live F' with rfl | ⟨v, g, e, e'⟩
      · rfl
      · exfalso
        obtain ⟨u, hu⟩ := fac_zero HH v j g
        rw [← e, hc, smul_dotProduct, smul_eq_mul] at hu
        have h1 : 0 < HF A s j (.inl p0) ⬝ᵥ x v j u := (x_far HH GG v j u).1 p0 fun i => GG.unc v i
        have c0 := (mul_eq_zero.1 hu).resolve_right h1.ne'
        obtain ⟨V, hV⟩ := nz F'
        rw [hc, c0, zero_smul, zero_dotProduct] at hV; exact lt_irrefl _ hV
    · obtain ⟨u, hu⟩ := fac_zero HH v j g
      obtain ⟨g', e1, e2⟩ := off F' v u (by rw [hc, smul_dotProduct, e, hu, smul_zero])
      have := (HH.pol v j).jf g g' c (by rw [← e1, hc, e])
      rw [e2, e', this]
  · -- comp
    intro y hy
    by_cases hv : ∀ v, 0 ≤ h j v ⬝ᵥ y
    · obtain ⟨c, z, c0, hz, e⟩ := GG.k1 j y (fun p => hy (.inl p)) hv
      choose d d0 hd using fun v => (HH.pol v j).comp (z v) (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ z v; rw [neg_dotProduct, (hz v).1, neg_zero]
        · exact (hz v).2 i
        · exact HH.phi v j _ (hz v).1 (hz v).2 σ)
      refine ⟨Sum.elim c fun q => d q.1 q.2, ?_, ?_⟩
      · rintro (b | ⟨v, u⟩); exacts [c0 b, d0 v u]
      · rw [Fintype.sum_sum_type, Fintype.sum_sigma, e]
        congr 1
        exact Finset.sum_congr rfl fun v _ => hd v
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      obtain ⟨d, d0, hd⟩ := (HH.pol v j).comp y (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ y; rw [neg_dotProduct]; linarith
        · exact hy (.inl (r v i))
        · exact hy (.inr ⟨v, σ⟩))
      refine ⟨Sum.elim (fun _ => 0) fun q => if e : q.1 = v then d (e ▸ q.2) else 0, ?_, ?_⟩
      · rintro (b | ⟨v', u⟩)
        · exact le_rfl
        · simp only [Sum.elim_inr]; split_ifs with e
          exacts [d0 _, le_rfl]
      · rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_single v]
        · simp only [Sum.elim_inl, zero_smul, Finset.sum_const_zero, zero_add, Sum.elim_inr, dite_true]
          exact hd
        · intro v' _ hne
          refine Finset.sum_eq_zero fun u _ => ?_
          simp only [Sum.elim_inr, dite_eq_right hne, zero_smul]
        · intro q; exact absurd (Finset.mem_univ v) q

end

end glue

end PT4.Dm

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`cl A g`: the closed chamber face of g for the forms A.

Chambers of a finite list of forms and piecewise linear bijections onto R^4. Part a of `Weld`.
(gens) double description: one more form f: keep the generators with f >= 0 and add f(r) s - f(s) r for f(r) > 0 > f(s). (rel) a linear relation between vectors of L: put the negative coefficients on the other side; T_y is additive on L and injective, so relations between the vectors and relations between the images are the same. (cover) take a direction d outside of the spans of the images that are not R^4; the points x + d/(n+1) are infinitely often in one chamber; its span is R^4, else d is in it; the inverse map is linear there, so x is in the chamber.

Notes on the statements. No cited theorem; no hypothesis but the ones written.

=== STATEMENTS
* cl, gens, Sd, Ln, Sp, cover : Chambers of a finite list of forms and piecewise linear bijections onto R^4. Part a of `Weld`. `cl A g`: the closed chamber face of g for the forms A.
* rep : a linear functional on R^W is a vector
* cl_gen : The generators of a chamber face in the orthant
* rel : Relations between vectors of L are relations between the values
* sp_all : The independence does not depend on the point
* comb : a vector of L is a fixed combination of the four vectors
* frm : a form with given values at four independent vectors, continuous
* const : (i): a form that is given on P in L has a constant value at each vector of L
* inv_ex : The linear inverse on a cone with `Sp`
-/

/-! # Facets joint compact: chambers

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm

section gen

variable {W : Type} [Fintype W]

/-- a linear functional on R^W is a vector -/
theorem rep (l : (W → ℝ) →ₗ[ℝ] ℝ) : ∃ w : W → ℝ, ∀ a, w ⬝ᵥ a = l a := by
  classical
  refine ⟨fun i => l (Pi.single i 1), fun a => ?_⟩
  conv_rhs => rw [← Finset.univ_sum_single a, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (a i) : W → ℝ) = a i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- FORMS TO GENERATORS -/
theorem gens (fs : Finset (W → ℝ)) : ∃ R : Finset (W → ℝ), (∀ r ∈ R, (∀ i, 0 ≤ r i) ∧ ∀ f ∈ fs, 0 ≤ f ⬝ᵥ r) ∧
    ∀ a : W → ℝ, (∀ i, 0 ≤ a i) → (∀ f ∈ fs, 0 ≤ f ⬝ᵥ a) → ∃ b : (W → ℝ) → ℝ, (∀ r, 0 ≤ b r) ∧ a = ∑ r ∈ R, b r • r := by
  classical
  induction fs using Finset.induction_on with
  | empty =>
    refine ⟨Finset.univ.image fun i => Pi.single i 1, fun r hr => ⟨fun k => ?_, by simp⟩, fun a ha _ => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      by_cases q : k = i
      · subst q; simp
      · simp [q]
    · refine ⟨fun r => ∑ i, if r = Pi.single i 1 then a i else 0, fun r => Finset.sum_nonneg fun i _ => by split_ifs; exacts [ha i, le_rfl], ?_⟩
      have inj : Function.Injective fun i : W => (Pi.single i 1 : W → ℝ) := fun i j h => by
        by_contra q
        have := congrFun h i
        simp [q] at this
      rw [Finset.sum_image fun i _ j _ h => inj h]
      have : ∀ i : W, (∑ k, if (Pi.single i 1 : W → ℝ) = Pi.single k 1 then a k else 0) = a i := fun i => by
        rw [Finset.sum_eq_single i (fun k _ q => ite_eq_right fun h => q (inj h).symm) (fun q => absurd (Finset.mem_univ i) q), ite_eq_left rfl]
      simp only [this]
      funext k; simp [Finset.sum_apply, Pi.single_apply]
  | insert f fs _ ih =>
    obtain ⟨R, h1, h2⟩ := ih
    let P := R.filter fun r => 0 < f ⬝ᵥ r
    let N := R.filter fun r => f ⬝ᵥ r < 0
    let Z := R.filter fun r => 0 ≤ f ⬝ᵥ r
    let s : (W → ℝ) × (W → ℝ) → W → ℝ := fun u => (f ⬝ᵥ u.1) • u.2 - (f ⬝ᵥ u.2) • u.1
    let R' := Z ∪ (P ×ˢ N).image s
    refine ⟨R', fun r hr => ?_, fun a ha hf => ?_⟩
    · rcases Finset.mem_union.1 hr with h | h
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 h
        exact ⟨(h1 r a).1, fun g hg => by rcases Finset.mem_insert.1 hg with rfl | q; exacts [b, (h1 r a).2 g q]⟩
      · obtain ⟨⟨u, v⟩, m, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨m1, m2⟩ := Finset.mem_product.1 m
        obtain ⟨u1, u2⟩ := Finset.mem_filter.1 m1; obtain ⟨v1, v2⟩ := Finset.mem_filter.1 m2
        simp only at u1 u2 v1 v2
        refine ⟨fun i => ?_, fun g hg => ?_⟩
        · show 0 ≤ (f ⬝ᵥ u) * v i - (f ⬝ᵥ v) * u i
          nlinarith [mul_nonneg u2.le ((h1 v v1).1 i), mul_nonneg (neg_pos.2 v2).le ((h1 u u1).1 i)]
        · show 0 ≤ g ⬝ᵥ ((f ⬝ᵥ u) • v - (f ⬝ᵥ v) • u)
          rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          rcases Finset.mem_insert.1 hg with rfl | q
          · linarith [mul_comm (g ⬝ᵥ u) (g ⬝ᵥ v)]
          · nlinarith [mul_nonneg u2.le ((h1 v v1).2 g q), mul_nonneg (neg_pos.2 v2).le ((h1 u u1).2 g q)]
    · obtain ⟨b, b0, hb⟩ := h2 a ha fun g hg => hf g (Finset.mem_insert_of_mem hg)
      -- it is enough to be in the span over the nonnegative numbers
      let H : Set (W → ℝ) := {x | ∃ b : (W → ℝ) → ℝ, (∀ r, 0 ≤ b r) ∧ x = ∑ r ∈ R', b r • r}
      have H0 : (0 : W → ℝ) ∈ H := ⟨0, fun _ => le_rfl, by simp⟩
      have Ha : ∀ x y, x ∈ H → y ∈ H → x + y ∈ H := fun x y ⟨b, b0, hb⟩ ⟨c, c0, hc⟩ => ⟨b + c, fun r => add_nonneg (b0 r) (c0 r), by rw [hb, hc, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => (add_smul _ _ _).symm⟩
      have Hm : ∀ (t : ℝ) x, 0 ≤ t → x ∈ R' → t • x ∈ H := fun t x t0 hx => ⟨fun r => if r = x then t else 0, fun r => by dsimp only; split_ifs; exacts [t0, le_rfl], by
        rw [Finset.sum_eq_single x (fun r _ q => by simp [q]) fun q => absurd hx q]; simp⟩
      have Hs : ∀ {ι : Type} (I : Finset ι) (g : ι → W → ℝ), (∀ i ∈ I, g i ∈ H) → ∑ i ∈ I, g i ∈ H := fun I g hg => Finset.sum_induction g (· ∈ H) Ha H0 hg
      set p := ∑ r ∈ P, b r * (f ⬝ᵥ r) with hp
      set q := ∑ r ∈ N, b r * -(f ⬝ᵥ r) with hq
      have sp : ∀ {M : Type} [AddCommMonoid M] (g : (W → ℝ) → M), ∑ r ∈ R, g r = ∑ r ∈ Z, g r + ∑ r ∈ N, g r := fun g => by
        rw [← Finset.sum_filter_add_sum_filter_not R (fun r => 0 ≤ f ⬝ᵥ r)]; simp only [not_le]; rfl
      have zp : ∀ r ∈ Z, r ∉ P → f ⬝ᵥ r = 0 := fun r hr hn => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hr
        exact le_antisymm (not_lt.1 fun k => hn (Finset.mem_filter.2 ⟨a, k⟩)) b
      have PZ : P ⊆ Z := fun r hr => by obtain ⟨a, b⟩ := Finset.mem_filter.1 hr; exact Finset.mem_filter.2 ⟨a, le_of_lt b⟩
      have zP : ∑ r ∈ Z, b r * (f ⬝ᵥ r) = p := (Finset.sum_subset PZ fun r hr hn => by rw [zp r hr hn, mul_zero]).symm
      have fa : f ⬝ᵥ a = p - q := by
        rw [hb, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
        rw [sp, zP, hq]; simp only [mul_neg, Finset.sum_neg_distrib]; ring
      have pq : q ≤ p := by have := hf f (Finset.mem_insert_self _ _); linarith
      have q0 : 0 ≤ q := Finset.sum_nonneg fun r hr => mul_nonneg (b0 r) (neg_pos.2 (Finset.mem_filter.1 hr).2).le
      have ZR : ∀ r ∈ Z, r ∈ R' := fun r hr => Finset.mem_union_left _ hr
      show a ∈ H
      rcases q0.eq_or_lt with q1 | q1
      · have nb : ∀ r ∈ N, b r = 0 := fun r hr => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun r hr => mul_nonneg (b0 r) (neg_pos.2 (Finset.mem_filter.1 hr).2).le).1 q1.symm r hr
          exact (mul_eq_zero.1 this).resolve_right (neg_pos.2 (Finset.mem_filter.1 hr).2).ne'
        rw [hb, sp, Finset.sum_eq_zero (s := N) fun r hr => by rw [nb r hr, zero_smul], add_zero]
        exact Hs _ _ fun r hr => Hm _ _ (b0 r) (ZR r hr)
      · have p0 : 0 < p := q1.trans_le pq
        have key : a = ∑ r ∈ Z, (b r * if 0 < f ⬝ᵥ r then 1 - q / p else 1) • r + ∑ u ∈ P ×ˢ N, (b u.1 * b u.2 / p) • s u := by
          have e1 : ∑ u ∈ P ×ˢ N, (b u.1 * b u.2 / p) • s u = ∑ r ∈ N, b r • r + (q / p) • ∑ r ∈ P, b r • r := by
            have : ∀ u, (b u.1 * b u.2 / p) • s u = (b u.1 * (f ⬝ᵥ u.1)) • ((b u.2 / p) • u.2) + (b u.2 * -(f ⬝ᵥ u.2)) • ((b u.1 / p) • u.1) := fun u => by
              show (b u.1 * b u.2 / p) • ((f ⬝ᵥ u.1) • u.2 - (f ⬝ᵥ u.2) • u.1) = _
              module
            simp only [this]
            rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
            simp only [← Finset.sum_smul, ← Finset.smul_sum]
            rw [← hp, ← hq]
            simp only [Finset.smul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_div_cancel₀ _ p0.ne']
            · exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, smul_smul]; congr 1; ring
          have e2 : ∑ r ∈ Z, (b r * if 0 < f ⬝ᵥ r then 1 - q / p else 1) • r = ∑ r ∈ Z, b r • r - (q / p) • ∑ r ∈ P, b r • r := by
            have e3 : (q / p) • ∑ r ∈ P, b r • r = ∑ r ∈ Z, if 0 < f ⬝ᵥ r then (q / p) • b r • r else 0 := by
              rw [Finset.smul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr (Finset.ext fun r => ?_) fun _ _ => rfl
              simp only [P, Z, Finset.mem_filter]
              exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b.le⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
            rw [e3, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs
            · rw [smul_smul, ← sub_smul]; congr 1; ring
            · rw [mul_one, sub_zero]
          rw [e1, e2, hb, sp]; abel
        rw [key]
        refine Ha _ _ (Hs _ _ fun r hr => Hm _ _ (mul_nonneg (b0 r) ?_) (ZR r hr)) (Hs _ _ fun u hu => Hm _ _ (div_nonneg (mul_nonneg (b0 _) (b0 _)) p0.le) (Finset.mem_union_right _ (Finset.mem_image_of_mem s hu)))
        split_ifs
        · rw [sub_nonneg, div_le_one p0]; exact pq
        · exact zero_le_one

/-! ## Chambers -/
/-- the closed chamber face of g -/
def cl (A : Finset (W → ℝ)) (g : W → ℝ) : Set (W → ℝ) := {a | ∀ f ∈ A, (0 ≤ f ⬝ᵥ g → 0 ≤ f ⬝ᵥ a) ∧ (f ⬝ᵥ g ≤ 0 → f ⬝ᵥ a ≤ 0)}

theorem cl_self (A : Finset (W → ℝ)) (g : W → ℝ) : g ∈ cl A g := fun _ _ => ⟨id, id⟩

theorem cl_mono {A B : Finset (W → ℝ)} (h : A ⊆ B) (g : W → ℝ) : cl B g ⊆ cl A g := fun _ ha f hf => ha f (h hf)

theorem cl_add {A : Finset (W → ℝ)} {g a b : W → ℝ} (ha : a ∈ cl A g) (hb : b ∈ cl A g) : a + b ∈ cl A g := fun f hf => by
  rw [dotProduct_add]; exact ⟨fun h => add_nonneg ((ha f hf).1 h) ((hb f hf).1 h), fun h => add_nonpos ((ha f hf).2 h) ((hb f hf).2 h)⟩

theorem cl_smul {A : Finset (W → ℝ)} {g a : W → ℝ} (ha : a ∈ cl A g) {t : ℝ} (t0 : 0 ≤ t) : t • a ∈ cl A g := fun f hf => by
  rw [dotProduct_smul, smul_eq_mul]; exact ⟨fun h => mul_nonneg t0 ((ha f hf).1 h), fun h => mul_nonpos_of_nonneg_of_nonpos t0 ((ha f hf).2 h)⟩

theorem cl_sign {A : Finset (W → ℝ)} {g a b : W → ℝ} (ha : a ∈ cl A g) (hb : b ∈ cl A g) : ∀ f ∈ A, 0 ≤ (f ⬝ᵥ a) * (f ⬝ᵥ b) := fun f hf => by
  rcases le_total 0 (f ⬝ᵥ g) with h | h
  · exact mul_nonneg ((ha f hf).1 h) ((hb f hf).1 h)
  · exact mul_nonneg_of_nonpos_of_nonpos ((ha f hf).2 h) ((hb f hf).2 h)

theorem cl_eq {A : Finset (W → ℝ)} {g g' : W → ℝ} (h : ∀ f : A, SignType.sign (f.1 ⬝ᵥ g) = SignType.sign (f.1 ⬝ᵥ g')) : cl A g = cl A g' := by
  have k : ∀ f ∈ A, (0 ≤ f ⬝ᵥ g ↔ 0 ≤ f ⬝ᵥ g') ∧ (f ⬝ᵥ g ≤ 0 ↔ f ⬝ᵥ g' ≤ 0) := fun f hf => by
    have := h ⟨f, hf⟩
    exact ⟨by rw [← sign_nonneg_iff, this, sign_nonneg_iff], by rw [← sign_nonpos_iff, this, sign_nonpos_iff]⟩
  ext a
  exact ⟨fun ha f hf => ⟨fun q => (ha f hf).1 ((k f hf).1.2 q), fun q => (ha f hf).2 ((k f hf).2.2 q)⟩, fun ha f hf => ⟨fun q => (ha f hf).1 ((k f hf).1.1 q), fun q => (ha f hf).2 ((k f hf).2.1 q)⟩⟩

/-- finitely many chamber faces -/
theorem cl_fin (A : Finset (W → ℝ)) (C : Set (W → ℝ)) : ∃ G : Finset (W → ℝ), (∀ g ∈ G, g ∈ C) ∧ ∀ g ∈ C, ∃ g' ∈ G, cl A g' = cl A g := by
  classical
  let σ : (W → ℝ) → A → SignType := fun g f => SignType.sign (f.1 ⬝ᵥ g)
  obtain ⟨s, hs, bij⟩ := Set.exists_subset_bijOn C σ
  have fin : s.Finite := bij.finite_iff_finite.2 (Set.toFinite _)
  refine ⟨fin.toFinset, fun g hg => hs (fin.mem_toFinset.1 hg), fun g hg => ?_⟩
  obtain ⟨g', h1, h2⟩ := bij.surjOn ⟨g, hg, rfl⟩
  exact ⟨g', fin.mem_toFinset.2 h1, cl_eq fun f => congrFun h2 f⟩

/-- the generators of a chamber face in the orthant -/
theorem cl_gen (A : Finset (W → ℝ)) (g : W → ℝ) (h0 : ∀ a ∈ cl A g, ∀ i, 0 ≤ a i) :
    ∃ R : Finset (W → ℝ), (∀ r ∈ R, r ∈ cl A g) ∧ ∀ a ∈ cl A g, ∃ b : (W → ℝ) → ℝ, (∀ r, 0 ≤ b r) ∧ a = ∑ r ∈ R, b r • r := by
  classical
  obtain ⟨R, h1, h2⟩ := gens ((A.filter fun f => 0 ≤ f ⬝ᵥ g) ∪ (A.filter fun f => f ⬝ᵥ g ≤ 0).image fun f => -f)
  refine ⟨R, fun r hr f hf => ⟨fun q => (h1 r hr).2 f (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hf, q⟩)), fun q => ?_⟩, fun a ha => h2 a (h0 a ha) fun f hf => ?_⟩
  · have := (h1 r hr).2 (-f) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf, q⟩)))
    rw [neg_dotProduct] at this; linarith
  · rcases Finset.mem_union.1 hf with q | q
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 q; exact (ha f a1).1 a2
    · obtain ⟨f', q', rfl⟩ := Finset.mem_image.1 q
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 q'
      rw [neg_dotProduct]; have := (ha f' a1).2 a2; linarith

section lin

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- g is additive and homogeneous on the convex cone L -/
structure Add (L : Set (W → ℝ)) (g : (W → ℝ) → V) : Prop where
  z : (0 : W → ℝ) ∈ L
  a : ∀ a ∈ L, ∀ b ∈ L, a + b ∈ L
  s : ∀ (t : ℝ), 0 ≤ t → ∀ a ∈ L, t • a ∈ L
  ga : ∀ a ∈ L, ∀ b ∈ L, g (a + b) = g a + g b
  gs : ∀ (t : ℝ), 0 ≤ t → ∀ a ∈ L, g (t • a) = t • g a

variable {L : Set (W → ℝ)} {g : (W → ℝ) → V}

theorem Add.zero (h : Add L g) : g 0 = 0 := by have := h.gs 0 le_rfl 0 h.z; rwa [zero_smul, zero_smul] at this

theorem Add.sum (h : Add L g) {ι : Type} (I : Finset ι) (b : ι → ℝ) (a : ι → W → ℝ) (b0 : ∀ i ∈ I, 0 ≤ b i) (ha : ∀ i ∈ I, a i ∈ L) : ∑ i ∈ I, b i • a i ∈ L ∧ g (∑ i ∈ I, b i • a i) = ∑ i ∈ I, b i • g (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨h.z, h.zero⟩
  | insert i I hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => b0 j (Finset.mem_insert_of_mem hj)) fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have m := h.s _ (b0 i (Finset.mem_insert_self _ _)) _ (ha i (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨h.a _ m _ h1, by rw [h.ga _ m _ h1, h2, h.gs _ (b0 i (Finset.mem_insert_self _ _)) _ (ha i (Finset.mem_insert_self _ _))]⟩

theorem pm {ι : Type} [Fintype ι] {M : Type} [AddCommGroup M] [Module ℝ M] (c : ι → ℝ) (a : ι → M) : ∑ i, c i • a i = ∑ i, max (c i) 0 • a i - ∑ i, max (-c i) 0 • a i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]; congr 1
  rcases le_total 0 (c i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- relations between vectors of L are relations between the values -/
theorem Add.rel (h : Add L g) {ι : Type} [Fintype ι] (c : ι → ℝ) (a : ι → W → ℝ) (ha : ∀ i, a i ∈ L) (e : ∑ i, c i • a i = 0) : ∑ i, c i • g (a i) = 0 := by
  rw [pm] at e ⊢
  rw [← (h.sum Finset.univ _ a (fun i _ => le_max_right (c i) 0) fun i _ => ha i).2, ← (h.sum Finset.univ _ a (fun i _ => le_max_right (-c i) 0) fun i _ => ha i).2, sub_eq_zero.1 e, sub_self]

theorem Add.rel' (h : Add L g) (inj : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b) {ι : Type} [Fintype ι] (c : ι → ℝ) (a : ι → W → ℝ) (ha : ∀ i, a i ∈ L) (e : ∑ i, c i • g (a i) = 0) : ∑ i, c i • a i = 0 := by
  rw [pm] at e ⊢
  have h1 := h.sum Finset.univ _ a (fun i _ => le_max_right (c i) 0) fun i _ => ha i
  have h2 := h.sum Finset.univ _ a (fun i _ => le_max_right (-c i) 0) fun i _ => ha i
  rw [← h1.2, ← h2.2] at e
  exact sub_eq_zero.2 (inj _ h1.1 _ h2.1 (sub_eq_zero.1 e))

theorem Add.sub (h : Add L g) {L' : Set (W → ℝ)} (z : (0 : W → ℝ) ∈ L') (a : ∀ a ∈ L', ∀ b ∈ L', a + b ∈ L') (s : ∀ (t : ℝ), 0 ≤ t → ∀ a ∈ L', t • a ∈ L') (l : L' ⊆ L) : Add L' g :=
  ⟨z, a, s, fun x hx y hy => h.ga x (l hx) y (l hy), fun t ht x hx => h.gs t ht x (l hx)⟩

/-- the linear extension -/
theorem Add.ext (h : Add L g) : ∃ M : (W → ℝ) →ₗ[ℝ] V, ∀ a ∈ L, M a = g a := by
  classical
  obtain ⟨b, bL, sp, li⟩ := exists_linearIndependent ℝ L
  have li' : LinearIndepOn ℝ id b := li
  let B := Module.Basis.extend li'
  let M : (W → ℝ) →ₗ[ℝ] V := B.constr ℝ fun v => g v.1
  have Mb : ∀ v ∈ b, M v = g v := fun v hv => by
    have m : v ∈ li'.extend (Set.subset_univ _) := li'.subset_extend _ hv
    have := B.constr_basis ℝ (fun v => g v.1) ⟨v, m⟩
    rwa [show B ⟨v, m⟩ = v from Module.Basis.extend_apply_self li' ⟨v, m⟩] at this
  refine ⟨M, fun a ha => ?_⟩
  have as : a ∈ Submodule.span ℝ b := by rw [sp]; exact Submodule.subset_span ha
  obtain ⟨n, c, v, hv⟩ := Submodule.mem_span_set'.1 as
  have e : ∑ o : Option (Fin n), (o.elim (-1) c : ℝ) • (o.elim a fun i => (v i).1 : W → ℝ) = 0 := by
    rw [Fintype.sum_option]; simp only [Option.elim]; rw [hv, neg_one_smul, neg_add_cancel]
  have := h.rel _ _ (fun o => by cases o with | none => exact ha | some i => exact bL (v i).2) e
  rw [Fintype.sum_option] at this; simp only [Option.elim] at this
  rw [neg_one_smul, neg_add_eq_zero] at this
  rw [this, ← hv, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Mb _ (v i).2]

end lin

variable {S : Type} [TopologicalSpace S]

/-- the points of the cone complex -/
def Cc (K : Set (Set W)) : Set (W → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ {i | a i ≠ 0} ∈ K}

/-- a family of piecewise linear bijections from the complex K to R^4, linear on the chambers of A0 -/
structure Sd (K : Set (Set W)) (A0 : Finset (W → ℝ)) (T : S → (W → ℝ) → EV 4) : Prop where
  co : ∀ i, ∃ f ∈ A0, ∀ a : W → ℝ, f ⬝ᵥ a = a i
  dn : ∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K
  ad : ∀ y a b, (∀ f ∈ A0, 0 ≤ (f ⬝ᵥ a) * (f ⬝ᵥ b)) → T y (a + b) = T y a + T y b
  hm : ∀ y (t : ℝ) a, 0 ≤ t → T y (t • a) = t • T y a
  ct : ∀ a, Continuous fun y => T y a
  inj : ∀ y, ∀ a ∈ Cc K, ∀ b ∈ Cc K, T y a = T y b → a = b
  sur : ∀ y x, ∃ a ∈ Cc K, T y a = x

variable {K : Set (Set W)} {A0 A : Finset (W → ℝ)} {T : S → (W → ℝ) → EV 4}

/-- a convex cone in the complex on which each T_y is additive -/
def Ln (K : Set (Set W)) (T : S → (W → ℝ) → EV 4) (L : Set (W → ℝ)) : Prop := L ⊆ Cc K ∧ (0 : W → ℝ) ∈ L ∧ (∀ a ∈ L, ∀ b ∈ L, a + b ∈ L) ∧ (∀ (t : ℝ), 0 ≤ t → ∀ a ∈ L, t • a ∈ L) ∧ ∀ y, ∀ a ∈ L, ∀ b ∈ L, T y (a + b) = T y a + T y b

theorem Ln.add (D : Sd K A0 T) {L : Set (W → ℝ)} (h : Ln K T L) (y : S) : Add L (T y) := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2 y, fun t ht a _ => D.hm y t a ht⟩

theorem cl_sub (D : Sd K A0 T) (hA : A0 ⊆ A) {g : W → ℝ} (hg : g ∈ Cc K) : cl A g ⊆ Cc K := fun a ha => by
  have k : ∀ i, 0 ≤ a i ∧ (g i = 0 → a i = 0) := fun i => by
    obtain ⟨f, hf, e⟩ := D.co i
    have := ha f (hA hf); rw [e, e] at this
    exact ⟨this.1 (hg.1 i), fun q => le_antisymm (this.2 q.le) (this.1 q.ge)⟩
  exact ⟨fun i => (k i).1, D.dn _ hg.2 _ fun i hi q => hi ((k i).2 q)⟩

theorem ln_cl (D : Sd K A0 T) (hA : A0 ⊆ A) {g : W → ℝ} (hg : g ∈ Cc K) : Ln K T (cl A g) :=
  ⟨cl_sub D hA hg, fun f _ => by rw [dotProduct_zero]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩, fun a ha b hb => cl_add ha hb, fun t ht a ha => cl_smul ha ht, fun y a ha b hb => D.ad y a b fun f hf => cl_sign ha hb f (hA hf)⟩

/-- four vectors with independent images -/
def Sp (T : S → (W → ℝ) → EV 4) (P : Set (W → ℝ)) : Prop := ∃ a : Fin 4 → W → ℝ, (∀ i, a i ∈ P) ∧ ∀ y, LinearIndependent ℝ fun i => T y (a i)

/-- the independence does not depend on the point -/
theorem sp_all (D : Sd K A0 T) {L : Set (W → ℝ)} (h : Ln K T L) {a : Fin 4 → W → ℝ} (ha : ∀ i, a i ∈ L) {y : S} (li : LinearIndependent ℝ fun i => T y (a i)) (y' : S) : LinearIndependent ℝ fun i => T y' (a i) := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  exact fun c hc => li c ((h.add D y).rel c a ha ((h.add D y').rel' (fun a ha b hb => D.inj y' a (h.1 ha) b (h.1 hb)) c a ha hc))

theorem li_span {v : Fin 4 → EV 4} (li : LinearIndependent ℝ v) (x : EV 4) : ∃ c : Fin 4 → ℝ, x = ∑ i, c i • v i := by
  have : x ∈ Submodule.span ℝ (Set.range v) := by rw [li.span_eq_top_of_card_eq_finrank (by simp)]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  exact ⟨c, hc.symm⟩

theorem sp_of_span (D : Sd K A0 T) {L : Set (W → ℝ)} (h : Ln K T L) {y : S} (sp : Submodule.span ℝ (T y '' L) = ⊤) : Sp T L := by
  classical
  obtain ⟨b, bs, e, li⟩ := exists_linearIndependent ℝ (T y '' L)
  let B : Module.Basis b ℝ (EV 4) := Module.Basis.mk li (by rw [Subtype.range_coe, e, sp])
  let τ : Fin 4 ≃ b := (Pi.basisFun ℝ (Fin 4)).indexEquiv B
  choose a ha ea using fun i => bs (τ i).2
  refine ⟨a, ha, sp_all D h ha (y := y) ?_⟩
  simp only [ea]
  exact li.comp τ τ.injective

/-- a vector of L is a fixed combination of the four vectors -/
theorem comb (D : Sd K A0 T) {L : Set (W → ℝ)} (h : Ln K T L) {a : Fin 4 → W → ℝ} (ha : ∀ i, a i ∈ L) (y : S) (li : LinearIndependent ℝ fun i => T y (a i)) {v : W → ℝ} (hv : v ∈ L) :
    ∃ c : Fin 4 → ℝ, v = ∑ i, c i • a i ∧ (∀ y, T y v = ∑ i, c i • T y (a i)) ∧ ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (g : (W → ℝ) → V), Add L g → g v = ∑ i, c i • g (a i) := by
  obtain ⟨c, hc⟩ := li_span li (T y v)
  have m : ∀ o : Option (Fin 4), (o.elim v a : W → ℝ) ∈ L := fun o => by cases o with | none => exact hv | some i => exact ha i
  have e := (h.add D y).rel' (fun a ha b hb => D.inj y a (h.1 ha) b (h.1 hb)) (fun o : Option (Fin 4) => (o.elim (-1) c : ℝ)) (fun o => o.elim v a) m (by
    rw [Fintype.sum_option]; simp only [Option.elim]; rw [hc, neg_one_smul, neg_add_cancel])
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (g : (W → ℝ) → V), Add L g → g v = ∑ i, c i • g (a i) := fun g hg => by
    have := hg.rel _ _ m e
    rw [Fintype.sum_option] at this; simp only [Option.elim] at this
    rwa [neg_one_smul, neg_add_eq_zero] at this
  refine ⟨c, ?_, fun y => k _ (h.add D y), k⟩
  rw [Fintype.sum_option] at e; simp only [Option.elim] at e
  rwa [neg_one_smul, neg_add_eq_zero] at e

/-- a form with given values at four independent vectors, continuous -/
theorem frm {a : Fin 4 → W → ℝ} (ct : ∀ a, Continuous fun y => T y a) (li : ∀ y, LinearIndependent ℝ fun i => T y (a i)) (h : Fin 4 → ℝ) : ∃ θ : S → EV 4, (∀ i, Continuous fun y => θ y i) ∧ ∀ y i, θ y ⬝ᵥ T y (a i) = h i := by
  let M : S → Matrix (Fin 4) (Fin 4) ℝ := fun y => Matrix.of fun i => T y (a i)
  have cM : Continuous M := continuous_matrix fun i j => (continuous_apply j).comp (ct (a i))
  have d0 : ∀ y, (M y).det ≠ 0 := fun y => by
    have : IsUnit (M y) := Matrix.linearIndependent_row_iff_isUnit.1 (li y)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  refine ⟨fun y => (M y).det⁻¹ • ((M y).adjugate *ᵥ h), fun i => ?_, fun y i => ?_⟩
  · have : Continuous fun y => (M y).det⁻¹ • ((M y).adjugate *ᵥ h) := (cM.matrix_det.inv₀ d0).smul (cM.matrix_adjugate.matrix_mulVec continuous_const)
    exact (continuous_apply i).comp this
  · have : M y *ᵥ ((M y).det⁻¹ • ((M y).adjugate *ᵥ h)) = h := by
      rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ (d0 y), one_smul]
    rw [dotProduct_comm]; exact congrFun this i

theorem form_ex (D : Sd K A0 T) {L : Set (W → ℝ)} (h : Ln K T L) (s : Sp T L) {η : (W → ℝ) → ℝ} (hη : Add L η) : ∃ θ : S → EV 4, (∀ i, Continuous fun y => θ y i) ∧ ∀ y, ∀ a ∈ L, θ y ⬝ᵥ T y a = η a := by
  obtain ⟨a, ha, li⟩ := s
  obtain ⟨θ, h1, h2⟩ := frm D.ct li fun i => η (a i)
  refine ⟨θ, h1, fun y v hv => ?_⟩
  obtain ⟨c, -, c2, c3⟩ := comb D h ha y (li y) hv
  rw [c2, c3 η hη, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, h2]

theorem form_un {P : Set (W → ℝ)} (s : Sp T P) {y : S} {θ θ' : EV 4} (h : ∀ a ∈ P, θ ⬝ᵥ T y a = θ' ⬝ᵥ T y a) : θ = θ' := by
  obtain ⟨a, ha, li⟩ := s
  suffices k : ∀ x : EV 4, θ ⬝ᵥ x = θ' ⬝ᵥ x by funext i; simpa using k (Pi.single i 1)
  intro x
  obtain ⟨c, rfl⟩ := li_span (li y) x
  rw [dotProduct_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, dotProduct_smul, h _ (ha i)]

/-- (i): a form that is given on P in L has a constant value at each vector of L -/
theorem const (D : Sd K A0 T) {L P : Set (W → ℝ)} (h : Ln K T L) (s : Sp T P) (PL : P ⊆ L) (η : (W → ℝ) → ℝ) [ne : Nonempty S] {v : W → ℝ} (hv : v ∈ L) : ∃ κ : ℝ, ∀ y θ, (∀ a ∈ P, θ ⬝ᵥ T y a = η a) → θ ⬝ᵥ T y v = κ := by
  obtain ⟨a, ha, li⟩ := s
  obtain ⟨y0⟩ := ne
  obtain ⟨c, -, c2, -⟩ := comb D h (fun i => PL (ha i)) y0 (li y0) hv
  refine ⟨∑ i, c i * η (a i), fun y θ hθ => ?_⟩
  rw [c2, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, hθ _ (ha i), smul_eq_mul]

/-- the linear inverse on a cone with `Sp` -/
theorem inv_ex (D : Sd K A0 T) {L : Set (W → ℝ)} (h : Ln K T L) (s : Sp T L) (y : S) : ∃ N : EV 4 →ₗ[ℝ] (W → ℝ), (∀ a ∈ L, N (T y a) = a) ∧ (∀ z, N z = 0 → z = 0) ∧ ∀ z, N z ∈ Submodule.span ℝ L := by
  obtain ⟨a, ha, li⟩ := s
  let B : Module.Basis (Fin 4) ℝ (EV 4) := Module.Basis.mk (li y) (by rw [(li y).span_eq_top_of_card_eq_finrank (by simp)])
  have eB : ∀ i, B i = T y (a i) := fun i => Module.Basis.mk_apply _ _ i
  let N := B.constr ℝ a
  have Ni : ∀ i, N (T y (a i)) = a i := fun i => by rw [← eB]; exact B.constr_basis ℝ a i
  have Nc : ∀ c : Fin 4 → ℝ, N (∑ i, c i • T y (a i)) = ∑ i, c i • a i := fun c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Ni]
  refine ⟨N, fun v hv => ?_, fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨c, c1, c2, -⟩ := comb D h ha y (li y) hv
    rw [c2, Nc, ← c1]
  · obtain ⟨c, rfl⟩ := li_span (li y) z
    rw [Nc] at hz
    exact (h.add D y).rel c a ha hz
  · obtain ⟨c, rfl⟩ := li_span (li y) z
    rw [Nc]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (ha i))

/-- each point of the complex is in a chamber with `Sp` -/
theorem cover (D : Sd K A0 T) (hA : A0 ⊆ A) [ne : Nonempty S] {a : W → ℝ} (ha : a ∈ Cc K) : ∃ g ∈ Cc K, Sp T (cl A g) ∧ a ∈ cl A g := by
  classical
  obtain ⟨y⟩ := ne
  obtain ⟨G, GC, hG⟩ := cl_fin A (Cc K)
  let V : (W → ℝ) → Submodule ℝ (EV 4) := fun g => Submodule.span ℝ (T y '' cl A g)
  obtain ⟨d, hd⟩ : ∃ d : EV 4, ∀ g ∈ G, V g ≠ ⊤ → d ∉ V g := by
    by_contra q; push Not at q
    have := Subspace.exists_eq_top_of_iUnion_eq_univ (k := ℝ) (E := EV 4) (p := fun g : {g : G // V g.1 ≠ ⊤} => V g.1.1) (Set.eq_univ_of_forall fun d => by
      obtain ⟨g, h1, h2, h3⟩ := q d; exact Set.mem_iUnion.2 ⟨⟨⟨g, h1⟩, h2⟩, h3⟩)
    obtain ⟨g, hg⟩ := this; exact g.2 hg
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have dinj : ∀ m n, δ m = δ n → m = n := fun m n h => by
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hn : (0 : ℝ) < n + 1 := by positivity
    simp only [δ] at h; rw [div_eq_div_iff hm.ne' hn.ne'] at h
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this
  choose b bC hb using fun n => D.sur y (T y a + δ n • d)
  choose g gG hg using fun n => hG (b n) (bC n)
  obtain ⟨⟨g0, g0G⟩, inf⟩ := Finite.exists_infinite_fiber fun n => (⟨g n, gG n⟩ : G)
  have mem : ∀ n, g n = g0 → b n ∈ cl A g0 := fun n h => by rw [← h, hg n]; exact cl_self _ _
  have inf' : {n | g n = g0}.Infinite := by
    have := Set.infinite_coe_iff.1 inf
    refine this.mono fun n hn => ?_
    exact congrArg Subtype.val (show (⟨g n, gG n⟩ : G) = ⟨g0, g0G⟩ from hn)
  have L := ln_cl D hA (GC g0 g0G)
  have top : V g0 = ⊤ := by
    by_contra q
    obtain ⟨m, hm, n, hn, mn⟩ := inf'.nontrivial
    have h1 : T y (b m) - T y (b n) ∈ V g0 := Submodule.sub_mem _ (Submodule.subset_span ⟨_, mem m hm, rfl⟩) (Submodule.subset_span ⟨_, mem n hn, rfl⟩)
    rw [hb, hb, add_sub_add_left_eq_sub, ← sub_smul] at h1
    have nz : δ m - δ n ≠ 0 := sub_ne_zero.2 fun h => mn (dinj _ _ h)
    have := Submodule.smul_mem _ (δ m - δ n)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ nz, one_smul] at this
    exact hd g0 g0G q this
  have sp := sp_of_span D L top
  refine ⟨g0, GC g0 g0G, sp, ?_⟩
  obtain ⟨N, N1, N2, -⟩ := inv_ex D L sp y
  have Nb : ∀ n, g n = g0 → b n = N (T y a) + δ n • N d := fun n hn => by rw [← N1 _ (mem n hn), hb, map_add, map_smul]
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have fr : ∃ᶠ n in atTop, g n = g0 := Nat.frequently_atTop_iff_infinite.2 inf'
  have m : N (T y a) ∈ cl A g0 := fun f hf => by
    have l : Tendsto (fun n => f ⬝ᵥ N (T y a) + δ n * (f ⬝ᵥ N d)) atTop (𝓝 (f ⬝ᵥ N (T y a))) := by
      have := (lim.mul_const (f ⬝ᵥ N d)).const_add (f ⬝ᵥ N (T y a)); rwa [zero_mul, add_zero] at this
    have e : ∀ n, g n = g0 → f ⬝ᵥ b n = f ⬝ᵥ N (T y a) + δ n * (f ⬝ᵥ N d) := fun n hn => by rw [Nb n hn, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun q => ge_of_tendsto_of_frequently l (fr.mono fun n hn => by rw [← e n hn]; exact (mem n hn f hf).1 q), fun q => le_of_tendsto_of_frequently l (fr.mono fun n hn => by rw [← e n hn]; exact (mem n hn f hf).2 q)⟩
  have : T y (N (T y a)) = T y a := sub_eq_zero.1 (N2 _ (by rw [map_sub, N1 _ m, sub_self]))
  rwa [D.inj y _ (L.1 m) _ ha this] at m

end gen

end PT4.Jq

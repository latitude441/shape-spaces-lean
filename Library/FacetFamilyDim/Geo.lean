/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Table
public import Library.FacetFamilyDim.Frame
public import Library.FacetEveryDimension.CutGeo

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The cuts along the edges for a family of cones, in every dimension.
As, with the sum form of the lower bound of a cut (`elowS`); at most D of the forms of one edge are 0 at a point (`TabR.four`).

Notes on the statements. The states form any type K; nothing is assumed on e(y), c(y) but `Sm` and `ParR`, so no compactness. D > 0. No cited theorem.

=== STATEMENTS
* ParR, geo_ofR : For a family of truncated cones of one type in R^(D+2), D > 0, with parameters e(y), c(y) that satisfy the smallness conditions `Sm` and `ParR` at each y, and an injective list q(y) of numbers, the cones cut along all edges and truncated by the caps are the data `Geo` of the glueing theorem (`geo_ofR`). No compactness is used.
* elowS : a cut against the sum of the forms of its edge
-/

/-! # Facet family dim: geo

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm PT4.Dm.Ct

open PT4.Dm.Prm (raysB moreB)

open PT4.Fa (qr)

variable {μ : Type} [Fintype μ] {δ : ℝ}

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

/-- the names of the forms of the capped cone at a corner: the four forms, and the cuts of the three edges -/
def rrR (C : Comb D G N L B) (v : G) : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → Option N ⊕ L × (Fin 3 ⊕ μ)
  | .inl m => .inl (some (C.Hv v m))
  | .inr (a, r) => .inr (C.ed v a, r)

/-- all forms of the capped cone -/
def cutR (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (th : L → EV (D + 2)) (e c : ℝ) (q : μ → ℝ) : Option N ⊕ L × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl none => ph
  | .inl (some n) => H n
  | .inr (l, r) => EcR (T l) e c q (fun i => H (C.tri l i)) s (th l) r

/-- the zeros at the bottom vertices -/
def zfR (C : Comb D G N L B) : Option N ⊕ L × (Fin 3 ⊕ μ) → B → Prop
  | .inl none, _ => True
  | .inl (some n), b => C.Zn n b
  | .inr _, _ => False

/-- the parameters of the edges -/
structure ParR (δ : ℝ) (C : Comb D G N L B) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (u : G → EV (D + 2)) (th : L → EV (D + 2)) (c : ℝ) (q : μ → ℝ) : Prop where
  t0 : ∀ l, th l ⬝ᵥ u (C.e0 l) = 0
  t1 : ∀ l, th l ⬝ᵥ u (C.e1 l) = 1
  kb : ∀ l r {y : EV (D + 2)}, (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → |c * qr q r * (th l ⬝ᵥ y)| ≤ δ * (s ⬝ᵥ y) ∧ c * qr q r * (th l ⬝ᵥ y) ≤ s ⬝ᵥ y / 1000
  tk : ∀ l y, (∀ i, H (C.tri l i) ⬝ᵥ y = 0) → s ⬝ᵥ y = 0 → th l ⬝ᵥ y = 0 → y = 0
  c0 : 0 < c

variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} (hT : ∀ l, TabR δ (T l)) {th : L → EV (D + 2)} {e c : ℝ} {q : μ → ℝ}

include hT in
/-- a cut against the sum of the forms of its edge -/
theorem ParR.elowS (P : ParR δ C H ph s u th c q) (e0 : 0 < e) (l : L) (r : Fin 3 ⊕ μ) {y : EV (D + 2)} (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) (h2 : 0 ≤ ph ⬝ᵥ y) :
    4 / 5 * ∑ i, H (C.tri l i) ⬝ᵥ y - 1001 / 1000 * (e * (s ⬝ᵥ y)) ≤ cutR C T H ph s th e c q (.inr (l, r)) ⬝ᵥ y := by
  show _ ≤ EcR _ _ _ _ _ _ _ _ ⬝ᵥ y
  rw [EcR_dot]
  have a := (P.kb l r h1 h2).2
  have b := mul_le_mul_of_nonneg_left a e0.le
  have d : 4 / 5 * ∑ i, H (C.tri l i) ⬝ᵥ y ≤ ∑ i, T l r i * (H (C.tri l i) ⬝ᵥ y) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hT l).lo r i) (h1 _)
  linarith

include hT in
theorem ParR.elow (P : ParR δ C H ph s u th c q) (e0 : 0 < e) (l : L) (r : Fin 3 ⊕ μ) (i : Fin D) {y : EV (D + 2)} (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) (h2 : 0 ≤ ph ⬝ᵥ y) :
    4 / 5 * (H (C.tri l i) ⬝ᵥ y) - 1001 / 1000 * (e * (s ⬝ᵥ y)) ≤ cutR C T H ph s th e c q (.inr (l, r)) ⬝ᵥ y := by
  show _ ≤ EcR _ _ _ _ _ _ _ _ ⬝ᵥ y
  rw [EcR_dot]
  have a := (P.kb l r h1 h2).2
  have b := mul_le_mul_of_nonneg_left a e0.le
  have d : T l r i * (H (C.tri l i) ⬝ᵥ y) ≤ ∑ i, T l r i * (H (C.tri l i) ⬝ᵥ y) :=
    Finset.single_le_sum (f := fun i => T l r i * (H (C.tri l i) ⬝ᵥ y)) (fun i _ => mul_nonneg (by linarith [(hT l).lo r i]) (h1 _)) (Finset.mem_univ i)
  have g := mul_le_mul_of_nonneg_right ((hT l).lo r i) (h1 (C.tri l i))
  linarith

include hT in
theorem extrR (R : Rlz C H ph s u f) (P : ParR δ C H ph s u th c q) (S : Sm C H ph s e) {y : EV (D + 2)} (y0 : y ≠ 0) (hy : ∀ p, 0 ≤ cutR C T H ph s th e c q p ⬝ᵥ y) (hh : ∀ v, 0 < hcap C H s e v ⬝ᵥ y)
    (hx : ∀ z, (∀ p, cutR C T H ph s th e c q p ⬝ᵥ y = 0 → cutR C T H ph s th e c q p ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y) : ∃ (b : B) (d : ℝ), 0 ≤ d ∧ y = d • f b := by
  classical
  have e0 := S.e0
  have h1 : ∀ n, 0 ≤ H n ⬝ᵥ y := fun n => hy (.inl (some n))
  have h2 : 0 ≤ ph ⬝ᵥ y := hy (.inl none)
  have s0 := R.s_pos h1 h2 y0
  have es : 0 < e * (s ⬝ᵥ y) := mul_pos e0 s0
  by_cases hE : ∃ l r, cutR C T H ph s th e c q (.inr (l, r)) ⬝ᵥ y = 0
  · exfalso
    obtain ⟨l, r0, hr⟩ := hE
    -- the three forms of the edge are small
    have sm : ∑ i, H (C.tri l i) ⬝ᵥ y ≤ 13 / 10 * (e * (s ⬝ᵥ y)) := by
      have hr' : EcR _ _ _ _ _ _ _ _ ⬝ᵥ y = 0 := hr
      rw [EcR_dot] at hr'
      have b := mul_le_mul_of_nonneg_left (P.kb l r0 h1 h2).2 e0.le
      have : 4 / 5 * ∑ i, H (C.tri l i) ⬝ᵥ y ≤ ∑ i, T l r0 i * (H (C.tri l i) ⬝ᵥ y) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hT l).lo r0 i) (h1 _)
      linarith
    have en : ∀ v a, C.ed v a = l → 38 * (e * (s ⬝ᵥ y)) < H (C.Hv v a.castSucc) ⬝ᵥ y := fun v a h => by
      have := hh v
      rw [hcap_dot, C.split v a (fun n => H n ⬝ᵥ y), h] at this
      linarith
    have off : ∀ n, (∀ i, C.tri l i ≠ n) → 38 * (e * (s ⬝ᵥ y)) < H n ⬝ᵥ y := fun n hn => by
      have one : ∀ v a, C.ed v a = l → (∃ m, C.Hv v m = n) → 38 * (e * (s ⬝ᵥ y)) < H n ⬝ᵥ y := by
        rintro v a h ⟨m, rfl⟩
        rcases C.cases v a m with rfl | ⟨i, rfl⟩
        · exact en v a h
        · exact absurd (by rw [C.qt, h]) (hn i)
      by_cases p0 : ∃ m, C.Hv (C.e0 l) m = n
      · obtain ⟨a, ha⟩ := C.at0 l; exact one _ a ha p0
      by_cases p1 : ∃ m, C.Hv (C.e1 l) m = n
      · obtain ⟨a, ha⟩ := C.at1 l; exact one _ a ha p1
      push Not at p0 p1
      have := (S.ne l y h1 h2).2 n p0 p1
      linarith
    have php : 0 < ph ⬝ᵥ y := by have := (S.ne l y h1 h2).1; linarith
    let g : Fin D ⊕ (Fin 3 ⊕ μ) → EV (D + 2) := Sum.elim (fun i => H (C.tri l i)) fun r => cutR C T H ph s th e c q (.inr (l, r))
    let X := Finset.univ.filter fun i => g i ⬝ᵥ y = 0
    have cX : X.card ≤ D := by
      let z : Fin D → ℝ := fun i => H (C.tri l i) ⬝ᵥ y / (e * (s ⬝ᵥ y))
      let b : Fin 3 ⊕ μ → ℝ := fun r => 1 + c * qr q r * (th l ⬝ᵥ y) / (s ⬝ᵥ y)
      have key : ∀ r, cutR C T H ph s th e c q (.inr (l, r)) ⬝ᵥ y = (e * (s ⬝ᵥ y)) * (∑ i, T l r i * z i - b r) := fun r => by
        show EcR _ _ _ _ _ _ _ _ ⬝ᵥ y = _
        rw [EcR_dot, mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [z]; field_simp
        · simp only [b]; field_simp
      have four := (hT l).four z b (fun i => div_nonneg (h1 _) es.le) (fun r => by
        obtain ⟨a1, a2⟩ := P.kb l r h1 h2
        simp only [b]
        rw [add_sub_cancel_left, abs_div, abs_of_pos s0, div_le_iff₀ s0]; exact a1) (fun r => by
        have := hy (.inr (l, r)); rw [key] at this
        linarith [nonneg_of_mul_nonneg_right this es])
        (Finset.univ.filter fun i => z i = 0) (Finset.univ.filter fun r => ∑ i, T l r i * z i = b r) (fun i hi => (Finset.mem_filter.1 hi).2) (fun r hr => (Finset.mem_filter.1 hr).2)
      refine le_trans ?_ four
      rw [← Finset.card_disjSum]
      refine Finset.card_le_card fun i hi => ?_
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases i with i | r
      · rw [Finset.inl_mem_disjSum, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show H (C.tri l i) ⬝ᵥ y / (e * (s ⬝ᵥ y)) = 0
        rw [show H (C.tri l i) ⬝ᵥ y = 0 from hi, zero_div]
      · rw [Finset.inr_mem_disjSum, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hi' : cutR C T H ph s th e c q (.inr (l, r)) ⬝ᵥ y = 0 := hi
        rw [key] at hi'
        exact sub_eq_zero.1 ((mul_eq_zero.1 hi').resolve_left es.ne')
    obtain ⟨z, z1, z2⟩ := moreB g X (by omega) y0
    have z1' : ∀ i, g i ⬝ᵥ y = 0 → g i ⬝ᵥ z = 0 := fun i hi => z1 i (by simp [X, hi])
    obtain ⟨d, hd⟩ := hx z (by
      rintro ((_ | n) | ⟨l', r⟩) hp
      · exact absurd hp php.ne'
      · by_cases k : ∃ i, C.tri l i = n
        · obtain ⟨i, rfl⟩ := k; exact z1' (.inl i) hp
        · push Not at k; have := off n k; have hp' : H n ⬝ᵥ y = 0 := hp; linarith
      · by_cases k : l' = l
        · subst k; exact z1' (.inr r) hp
        · obtain ⟨i, hi⟩ : ∃ i, ∀ i', C.tri l i' ≠ C.tri l' i := by
            by_contra hc; push Not at hc; exact k (C.other hc)
          have a1 := P.elow hT e0 l' r i h1 h2
          have a2 := off _ hi
          rw [hp] at a1; linarith)
    exact z2 d hd
  · push Not at hE
    obtain ⟨cu, cf, u0, f0, hv⟩ := R.comp y h1 h2
    have van : ∀ (z : EV (D + 2)), (∀ p : Option N, cutR C T H ph s th e c q (.inl p) ⬝ᵥ y = 0 → cutR C T H ph s th e c q (.inl p) ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y := fun z hz =>
      hx z (by rintro (p | ⟨l, r⟩) hp; exacts [hz p hp, absurd hp (hE l r)])
    have nu : ∀ (p : Option N) v, 0 ≤ cutR C T H ph s th e c q (.inl p) ⬝ᵥ u v := by rintro (_ | n) v; exacts [(R.up v).le, (R.un n v).1]
    have nf : ∀ (p : Option N) v, 0 ≤ cutR C T H ph s th e c q (.inl p) ⬝ᵥ f v := by rintro (_ | n) v; exacts [(R.fp v).ge, (R.fn n v).1]
    have zz : ∀ p : Option N, cutR C T H ph s th e c q (.inl p) ⬝ᵥ y = 0 → (∀ v, cu v ≠ 0 → cutR C T H ph s th e c q (.inl p) ⬝ᵥ u v = 0) ∧ ∀ b, cf b ≠ 0 → cutR C T H ph s th e c q (.inl p) ⬝ᵥ f b = 0 := fun p hp => by
      rw [Rlz.val hv] at hp
      have s1 := fun v (_ : v ∈ Finset.univ) => mul_nonneg (u0 v) (nu p v)
      have s2 := fun v (_ : v ∈ Finset.univ) => mul_nonneg (f0 v) (nf p v)
      obtain ⟨p1, p2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg s1) (Finset.sum_nonneg s2)).1 hp
      exact ⟨fun v hv => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg s1).1 p1 v (Finset.mem_univ v))).resolve_left hv,
        fun v hv => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg s2).1 p2 v (Finset.mem_univ v))).resolve_left hv⟩
    by_cases k : ∃ v, cu v ≠ 0
    · exfalso
      obtain ⟨v, hv0⟩ := k
      obtain ⟨d, hd⟩ := van (u v) fun p hp => (zz p hp).1 v hv0
      have q1 : s ⬝ᵥ u v = d * (s ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      have q2 : hcap C H s e v ⬝ᵥ u v = d * (hcap C H s e v ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      rw [R.us] at q1
      rw [hcap_dot, R.us, Finset.sum_eq_zero fun m _ => (R.un _ v).2.2 ⟨m, rfl⟩] at q2
      have d0 : 0 < d := pos_of_mul_pos_left (by linarith) s0.le
      have := mul_pos d0 (hh v)
      linarith
    · push Not at k
      by_cases k' : ∃ b, cf b ≠ 0
      · obtain ⟨b, hb⟩ := k'
        obtain ⟨d, hd⟩ := van (f b) fun p hp => (zz p hp).2 b hb
        have q1 : s ⬝ᵥ f b = d * (s ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
        rw [R.fs] at q1
        have d0 : 0 < d := pos_of_mul_pos_left (by linarith) s0.le
        exact ⟨b, d⁻¹, (inv_pos.2 d0).le, by rw [hd, smul_smul, inv_mul_cancel₀ d0.ne', one_smul]⟩
      · push Not at k'
        exact absurd (by rw [hv]; simp [k, k']) y0

include hT in
theorem farR (R : Rlz C H ph s u f) (P : ParR δ C H ph s u th c q) (S : Sm C H ph s e) (v : G) (y : EV (D + 2)) (y0 : y ≠ 0) (hh : hcap C H s e v ⬝ᵥ y ≤ 0)
    (hy : ∀ i, 0 ≤ cutR C T H ph s th e c q (rrR C v i) ⬝ᵥ y) :
    (∀ p, (∀ i, rrR C v i ≠ p) → 0 < cutR C T H ph s th e c q p ⬝ᵥ y) ∧ ∀ w, w ≠ v → 0 < hcap C H s e w ⬝ᵥ y := by
  obtain ⟨s0, h1, h2, h3⟩ := S.nc v y y0 (fun m => hy (.inl m)) hh
  have e0 := S.e0
  have es : 0 < e * (s ⬝ᵥ y) := mul_pos e0 s0
  have h2' : 0 ≤ ph ⬝ᵥ y := by linarith
  refine ⟨?_, fun w hw => ?_⟩
  · rintro ((_ | n) | ⟨l, r⟩) hp
    · show 0 < ph ⬝ᵥ y; linarith
    · have := h3 n fun m k => hp (.inl m) (by rw [← k]; rfl)
      show 0 < H n ⬝ᵥ y; linarith
    · obtain ⟨i, hi⟩ : ∃ i, ∀ m, C.Hv v m ≠ C.tri l i := by
        by_contra k; push Not at k
        obtain ⟨a, ha⟩ : ∃ a, C.ed v a = l := by
          rcases C.only l v k with k | k <;> rw [k]
          exacts [C.at0 l, C.at1 l]
        exact hp (.inr (a, r)) (by rw [← ha]; rfl)
      have a1 := P.elow hT e0 l r i h1 h2'
      have a2 := h3 _ hi
      linarith
  · obtain ⟨m, hm⟩ : ∃ m, ∀ m', C.Hv v m' ≠ C.Hv w m := by
      by_contra k; push Not at k; exact hw (C.inj w v k)
    have a1 := h3 _ hm
    have a2 : H (C.Hv w m) ⬝ᵥ y ≤ ∑ m, H (C.Hv w m) ⬝ᵥ y := Finset.single_le_sum (f := fun m => H (C.Hv w m) ⬝ᵥ y) (fun m _ => h1 _) (Finset.mem_univ m)
    rw [hcap_dot]; linarith

include hT in
theorem fzR (R : Rlz C H ph s u f) (P : ParR δ C H ph s u th c q) (S : Sm C H ph s e) (p : Option N ⊕ L × (Fin 3 ⊕ μ)) (b : B) :
    0 ≤ cutR C T H ph s th e c q p ⬝ᵥ f b ∧ (cutR C T H ph s th e c q p ⬝ᵥ f b = 0 ↔ zfR C p b) := by
  rcases p with (_ | n) | ⟨l, r⟩
  · exact ⟨(R.fp b).ge, iff_of_true (R.fp b) trivial⟩
  · exact R.fn n b
  · have hfn := fun n => (R.fn n b).1
    have hfp := (R.fp b).ge
    have a1 := (S.ne l _ hfn hfp).1
    rw [R.fp, R.fs, zero_add, mul_one] at a1
    have a2 := P.elowS hT S.e0 l r hfn hfp
    rw [R.fs, mul_one] at a2
    have : 0 < cutR C T H ph s th e c q (.inr (l, r)) ⬝ᵥ f b := by
      have := S.e0; linarith
    exact ⟨this.le, iff_of_false this.ne' id⟩

include hT in
theorem k1R (R : Rlz C H ph s u f) (P : ParR δ C H ph s u th c q) (S : Sm C H ph s e) : ∀ y, (∀ p, 0 ≤ cutR C T H ph s th e c q p ⬝ᵥ y) → (∀ v, 0 ≤ hcap C H s e v ⬝ᵥ y) →
    ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, hcap C H s e v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ cutR C T H ph s th e c q (rrR C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v := by
  classical
  intro y hA hh
  refine raysB (κ := (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ G) (Sum.elim (cutR C T H ph s th e c q) (hcap C H s e)) ?_
    (fun y => ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, hcap C H s e v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ cutR C T H ph s th e c q (rrR C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v)
    ?_ ?_ ?_ ?_ y (by rintro (p | v); exacts [hA p, hh v])
  · intro y hy
    by_contra y0
    have a1 : ∀ n, H n ⬝ᵥ y = 0 := fun n => hy (.inl (.inl (some n)))
    have a2 : ph ⬝ᵥ y = 0 := hy (.inl (.inl none))
    have b1 := R.s_pos (fun n => (a1 n).ge) a2.ge y0
    have b2 := R.s_pos (y := -y) (fun n => by rw [dotProduct_neg, a1, neg_zero]) (by rw [dotProduct_neg, a2, neg_zero]) (neg_ne_zero.2 y0)
    rw [dotProduct_neg] at b2; linarith
  · exact ⟨0, 0, fun _ => le_rfl, fun v => ⟨by simp, fun i => by simp⟩, by simp⟩
  · rintro y y' ⟨a, z, a0, hz, rfl⟩ ⟨a', z', a0', hz', rfl⟩
    refine ⟨a + a', z + z', fun b => add_nonneg (a0 b) (a0' b), fun v => ⟨by rw [Pi.add_apply, dotProduct_add, (hz v).1, (hz' v).1, add_zero], fun i => by
      rw [Pi.add_apply, dotProduct_add]; exact add_nonneg ((hz v).2 i) ((hz' v).2 i)⟩, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  · rintro t y t0 ⟨a, z, a0, hz, rfl⟩
    refine ⟨fun b => t * a b, fun v => t • z v, fun b => mul_nonneg t0 (a0 b), fun v => ⟨by rw [dotProduct_smul, (hz v).1, smul_zero], fun i => by
      rw [dotProduct_smul]; exact mul_nonneg t0 ((hz v).2 i)⟩, ?_⟩
    simp only [smul_add, Finset.smul_sum, smul_smul]
  · intro y y0 hy hx
    by_cases k : ∃ v, hcap C H s e v ⬝ᵥ y = 0
    · obtain ⟨v, hv⟩ := k
      refine ⟨0, Pi.single v y, fun _ => le_rfl, fun w => ?_, by simp⟩
      by_cases h : w = v
      · subst h; rw [Pi.single_eq_same]; exact ⟨hv, fun i => hy (.inl _)⟩
      · rw [Pi.single_eq_of_ne h]; simp
    · push Not at k
      obtain ⟨b, d, d0, h⟩ := extrR hT R P S y0 (fun p => hy (.inl p)) (fun v => lt_of_le_of_ne (hy (.inr v)) (k v).symm) fun z hz => hx z (by
        rintro (p | v) hp; exacts [hz p hp, absurd hp (k v)])
      refine ⟨Pi.single b d, 0, fun w => ?_, fun v => ⟨by simp, fun i => by simp⟩, ?_⟩
      · by_cases h : w = b
        · subst h; rw [Pi.single_eq_same]; exact d0
        · rw [Pi.single_eq_of_ne h]
      · rw [h, Finset.sum_eq_single b (fun w _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp)]; simp

/-- LEMMA 2 for all states at once -/
theorem geo_ofR [Nonempty G] (hD : 0 < D) {K : Type} {H : K → N → EV (D + 2)} {ph s : K → EV (D + 2)} {u : K → G → EV (D + 2)} {f : K → B → EV (D + 2)} {th : K → L → EV (D + 2)} {q : K → μ → ℝ} {e c : K → ℝ} (R : ∀ j, Rlz C (H j) (ph j) (s j) (u j) (f j))
    (P : ∀ j, ParR δ C (H j) (ph j) (s j) (u j) (th j) (c j) (q j)) (S : ∀ j, Sm C (H j) (ph j) (s j) (e j)) (hT : ∀ l, TabR δ (T l)) (qi : Function.Injective q) :
    Geo (fun j => cutR C T (H j) (ph j) (s j) (th j) (e j) (c j) (q j)) (fun j => hcap C (H j) (s j) (e j)) f (rrR C) (.inl none) (zfR C) (adj C) where
  ln j := ⟨s j, fun y y0 hy => (R j).s_pos (fun n => hy (.inl (some n))) (hy (.inl none)) y0⟩
  cov := by
    rintro ((_ | n) | ⟨l, r⟩) hp
    · exact absurd rfl hp
    · obtain ⟨v, m, rfl⟩ := C.cov n; exact ⟨v, .inl m, rfl⟩
    · obtain ⟨a, ha⟩ := C.at0 l; exact ⟨C.e0 l, .inr (a, r), by rw [← ha]; simp only [rrR, ha]⟩
  unc := by rintro v (m | ⟨a, r⟩) <;> simp [rrR]
  k1 j y h1 h2 := k1R hT (R j) (P j) (S j) y h1 h2
  far j v y y0 h1 h2 := farR hT (R j) (P j) (S j) v y y0 h1 h2
  fn j p b := fzR hT (R j) (P j) (S j) p b
  fh j v b := by
    by_contra hc; push Not at hc
    obtain ⟨a1, _, a2, _⟩ := (S j).nc v (f j b) ((R j).f_ne b) (fun m => ((R j).fn _ b).1) hc
    rw [(R j).fp] at a2
    have := mul_pos (S j).e0 a1; linarith
  f0 b := by obtain ⟨v⟩ := ‹Nonempty G›; exact ⟨v, .inr (⟨0, hD⟩, .inl 0), id⟩
  fk j b y hy := (R j).fk b y fun n hn => by obtain ⟨v, m, rfl⟩ := C.cov n; exact hy v (.inl m) hn
  fi b b' h := C.fi b b' fun n hn => h (.inl (some n)) hn
  z0 b := trivial
  k0 j y hy := (R j).k0 y hy
  frame := by
    intro v v' hv j j' Θ hΘ
    obtain ⟨l, hl⟩ := hv
    have com : ∀ p, (∃ i, rrR C (C.e0 l) i = p) → (∃ i, rrR C (C.e1 l) i = p) → ∃ d : ℝ, 0 < d ∧ ∀ y, cutR C T (H j') (ph j') (s j') (th j') (e j') (c j') (q j') p ⬝ᵥ Θ y = d * (cutR C T (H j) (ph j) (s j) (th j) (e j) (c j) (q j) p ⬝ᵥ y) := by
      rintro p ⟨i, h1⟩ ⟨i', h2⟩
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hΘ i i' (h1.trans h2.symm); rwa [h1] at this
      · have := hΘ i' i (h2.trans h1.symm); rwa [h2] at this
    obtain ⟨a, ha⟩ := C.at0 l
    obtain ⟨a', ha'⟩ := C.at1 l
    have tz : ∀ i, H j (C.tri l i) ⬝ᵥ u j (C.e0 l) = 0 := fun i => ((R j).un _ _).2.2 ⟨C.q _ a i, by rw [C.qt, ha]⟩
    have tw : ∀ i, H j (C.tri l i) ⬝ᵥ u j (C.e1 l) = 0 := fun i => ((R j).un _ _).2.2 ⟨C.q _ a' i, by rw [C.qt, ha']⟩
    obtain ⟨h1, h2⟩ := frameR (hT l).dt (S j).e0 (S j').e0 (P j).c0 (P j').c0 (q := q j) (q' := q j') (H := fun i => H j (C.tri l i)) (H' := fun i => H j' (C.tri l i)) (S := s j) (S' := s j') (t := th j l) (t' := th j' l)
      tz tw ((R j).us _) ((R j).us _) ((P j).t0 l) ((P j).t1 l) ((R j).ind l) Θ
      (fun i => com (.inl (some (C.tri l i))) ⟨.inl (C.q (C.e0 l) a i), by simp only [rrR, C.qt, ha]⟩ ⟨.inl (C.q (C.e1 l) a' i), by simp only [rrR, C.qt, ha']⟩)
      (fun r => com (.inr (l, r)) ⟨.inr (a, r), by simp only [rrR, ha]⟩ ⟨.inr (a', r), by simp only [rrR, ha']⟩)
    obtain rfl := qi h1
    obtain ⟨m, m0, h2⟩ := h2 rfl rfl
    refine ⟨rfl, m, m0, fun y => sub_eq_zero.1 ?_⟩
    refine (P j).tk l _ (fun i => ?_) ?_ ?_ <;> rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    · rw [h2.1, sub_self]
    · rw [h2.2.1, sub_self]
    · rw [h2.2.2, sub_self]
  con := C.con
  edge := by obtain ⟨v⟩ := ‹Nonempty G›; exact ⟨C.e0 (C.ed v ⟨0, hD⟩), C.e1 (C.ed v ⟨0, hD⟩), _, .inl ⟨rfl, rfl⟩⟩

end PT4.Fdm

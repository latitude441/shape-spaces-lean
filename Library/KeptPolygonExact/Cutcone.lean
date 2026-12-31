/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueNames
public import Library.TwoPolygonsJoint.CutDepth
public import Library.TwoPolygonsJoint.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.4. Written from the Lean proof.

The cone over X_y is cut at each edge l of the special graph by several forms, and each cut can lean by its own small form ka(l, r). Of these leans the proofs use only two bounds on the cone (KbK): |ka(l,r)(y)| <= delta s(y), and ka(l,r)(y) <= s(y)/1000, where s is the form with the value 1 on the points of the polytope. Let z be an extreme vector of the cut cone that is on no cap form. If z is on a cut of the edge l, then all forms that do not belong to l are at least 38 e s(z), and at most D of the forms at l are 0 at z, so z is not extreme. If z is on no cut, then z is a vertex of the first polytope. It is not one of the cut-off vertices, because the cap form of such a vertex is negative there. So z is a marked vertex. On the part behind a cap all other forms are positive, because the cuts are small.

=== STATEMENTS
* k1K : Let the leans of the cuts satisfy the two bounds. Then each vector on which all facet forms, all cuts and all cap forms are >= 0 is a sum of non-negative multiples of the marked vertices and of vectors z_v, one for each cut-off vertex v, such that the cap form of v is 0 at z_v and all forms that belong to v are >= 0 at z_v.
* farK : Let the leans of the cuts satisfy the two bounds, and let y be a non-zero vector at which the cap form of v is <= 0 and all forms that belong to v are >= 0. Then all other facet forms and cuts are positive at y, and the cap forms of all other vertices are positive at y.
* fzK : Let the leans of the cuts satisfy the two bounds. Then each facet form and each cut is >= 0 at each marked vertex, and it is 0 there exactly if the table of the zeros says so: a facet form as in the first polytope, a cut never.
-/

/-! # Kept polygon exact: cutcone

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Kg

open PT4.Dm PT4.Jc

open PT4.Dm.Prm (raysB moreB)

open PT4.Fdm (TabR EcR EcR_dot)

open PT4.Fa (qr)

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {μ : Type} [Fintype μ] {δ : ℝ}

/-- all forms of the cut cone; ka l r is the lean of the cut r of the edge l -/
def cutK (C : CombJ D G N L B J) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (s : EV (D + 2)) (e : ℝ) (ka : L → (Fin 3 ⊕ μ) → EV (D + 2)) : N ⊕ L × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl n => H n
  | .inr (l, r) => ∑ i, T l r i • H (C.tri l i) - e • (s + ka l r)

theorem cutK_dot (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (s : EV (D + 2)) (e : ℝ) (ka : L → (Fin 3 ⊕ μ) → EV (D + 2)) (l r y) :
    cutK C T H s e ka (.inr (l, r)) ⬝ᵥ y = ∑ i, T l r i * (H (C.tri l i) ⬝ᵥ y) - e * (s ⬝ᵥ y + ka l r ⬝ᵥ y) := by
  simp only [cutK, sub_dotProduct, sum_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul]

/-- the leans are small on the cone -/
def KbK (δ : ℝ) (H : N → EV (D + 2)) (s : EV (D + 2)) (ka : L → (Fin 3 ⊕ μ) → EV (D + 2)) : Prop :=
  ∀ l r {y : EV (D + 2)}, (∀ n, 0 ≤ H n ⬝ᵥ y) → |ka l r ⬝ᵥ y| ≤ δ * (s ⬝ᵥ y) ∧ ka l r ⬝ᵥ y ≤ s ⬝ᵥ y / 1000

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} (hT : ∀ l, TabR δ (T l)) {ka : L → (Fin 3 ⊕ μ) → EV (D + 2)} {e : ℝ}

include hT in
theorem KbK.elowS (P : KbK δ H s ka) (e0 : 0 < e) (l : L) (r : Fin 3 ⊕ μ) {y : EV (D + 2)} (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) :
    4 / 5 * ∑ i, H (C.tri l i) ⬝ᵥ y - 1001 / 1000 * (e * (s ⬝ᵥ y)) ≤ cutK C T H s e ka (.inr (l, r)) ⬝ᵥ y := by
  show _ ≤ cutK _ _ _ _ _ _ _ ⬝ᵥ y
  rw [cutK_dot]
  have a := (P l r h1).2
  have b := mul_le_mul_of_nonneg_left a e0.le
  have d : 4 / 5 * ∑ i, H (C.tri l i) ⬝ᵥ y ≤ ∑ i, T l r i * (H (C.tri l i) ⬝ᵥ y) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hT l).lo r i) (h1 _)
  linarith

include hT in
theorem KbK.elow (P : KbK δ H s ka) (e0 : 0 < e) (l : L) (r : Fin 3 ⊕ μ) (i : Fin D) {y : EV (D + 2)} (h1 : ∀ n, 0 ≤ H n ⬝ᵥ y) :
    4 / 5 * (H (C.tri l i) ⬝ᵥ y) - 1001 / 1000 * (e * (s ⬝ᵥ y)) ≤ cutK C T H s e ka (.inr (l, r)) ⬝ᵥ y := by
  refine le_trans ?_ (P.elowS (C := C) hT e0 l r h1)
  have := Finset.single_le_sum (f := fun i => H (C.tri l i) ⬝ᵥ y) (fun i _ => h1 _) (Finset.mem_univ i)
  linarith

include hT in
theorem extrK (R : RlzJ C H s u f) (P : KbK δ H s ka) (S : SmJ C H s f e) {y : EV (D + 2)} (y0 : y ≠ 0) (hy : ∀ p, 0 ≤ cutK C T H s e ka p ⬝ᵥ y) (hh : ∀ v, 0 < capJ C H s e v ⬝ᵥ y)
    (hx : ∀ z, (∀ p, cutK C T H s e ka p ⬝ᵥ y = 0 → cutK C T H s e ka p ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y) : ∃ (b : B) (d : ℝ), 0 ≤ d ∧ y = d • f b := by
  classical
  have e0 := S.e0
  have h1 : ∀ n, 0 ≤ H n ⬝ᵥ y := fun n => hy (.inl n)
  have s0 := R.s_pos h1 y0
  have es : 0 < e * (s ⬝ᵥ y) := mul_pos e0 s0
  by_cases hE : ∃ l r, cutK C T H s e ka (.inr (l, r)) ⬝ᵥ y = 0
  · exfalso
    obtain ⟨l, r0, hr⟩ := hE
    -- the three forms of the edge are small
    have sm : ∑ i, H (C.tri l i) ⬝ᵥ y ≤ 13 / 10 * (e * (s ⬝ᵥ y)) := by
      have hr' : cutK _ _ _ _ _ _ _ ⬝ᵥ y = 0 := hr
      rw [cutK_dot] at hr'
      have b := mul_le_mul_of_nonneg_left (P l r0 h1).2 e0.le
      have : 4 / 5 * ∑ i, H (C.tri l i) ⬝ᵥ y ≤ ∑ i, T l r0 i * (H (C.tri l i) ⬝ᵥ y) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hT l).lo r0 i) (h1 _)
      linarith
    have en : ∀ v a, C.ed v a = l → 38 * (e * (s ⬝ᵥ y)) < H (C.Hv v (C.ax v a)) ⬝ᵥ y := fun v a h => by
      have := hh v
      rw [capJ_dot, C.split v a (fun n => H n ⬝ᵥ y), h] at this
      linarith
    have off : ∀ n, (∀ i, C.tri l i ≠ n) → 38 * (e * (s ⬝ᵥ y)) < H n ⬝ᵥ y := fun n hn => by
      have one : ∀ v a, C.ed v a = l → (∃ m, C.Hv v m = n) → 38 * (e * (s ⬝ᵥ y)) < H n ⬝ᵥ y := by
        rintro v a h ⟨m, rfl⟩
        rcases (C.qp v).cases a m with rfl | ⟨i, rfl⟩
        · exact en v a h
        · exact absurd (by rw [C.qt, h]) (hn i)
      by_cases p0 : ∃ m, C.Hv (C.e0 l) m = n
      · obtain ⟨a, ha⟩ := C.at0 l; exact one _ a ha p0
      by_cases p1 : ∃ m, C.Hv (C.e1 l) m = n
      · obtain ⟨a, ha⟩ := C.at1 l; exact one _ a ha p1
      push Not at p0 p1
      have := S.ne l y h1 n p0 p1
      linarith
    let g : Fin D ⊕ (Fin 3 ⊕ μ) → EV (D + 2) := Sum.elim (fun i => H (C.tri l i)) fun r => cutK C T H s e ka (.inr (l, r))
    let X := Finset.univ.filter fun i => g i ⬝ᵥ y = 0
    have cX : X.card ≤ D := by
      let z : Fin D → ℝ := fun i => H (C.tri l i) ⬝ᵥ y / (e * (s ⬝ᵥ y))
      let b : Fin 3 ⊕ μ → ℝ := fun r => 1 + ka l r ⬝ᵥ y / (s ⬝ᵥ y)
      have key : ∀ r, cutK C T H s e ka (.inr (l, r)) ⬝ᵥ y = (e * (s ⬝ᵥ y)) * (∑ i, T l r i * z i - b r) := fun r => by
        show cutK _ _ _ _ _ _ _ ⬝ᵥ y = _
        rw [cutK_dot, mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [z]; field_simp
        · simp only [b]; field_simp
      have four := (hT l).four z b (fun i => div_nonneg (h1 _) es.le) (fun r => by
        obtain ⟨a1, a2⟩ := P l r h1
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
        have hi' : cutK C T H s e ka (.inr (l, r)) ⬝ᵥ y = 0 := hi
        rw [key] at hi'
        exact sub_eq_zero.1 ((mul_eq_zero.1 hi').resolve_left es.ne')
    obtain ⟨z, z1, z2⟩ := moreB g X (by omega) y0
    have z1' : ∀ i, g i ⬝ᵥ y = 0 → g i ⬝ᵥ z = 0 := fun i hi => z1 i (by simp [X, hi])
    obtain ⟨d, hd⟩ := hx z (by
      rintro (n | ⟨l', r⟩) hp
      · by_cases k : ∃ i, C.tri l i = n
        · obtain ⟨i, rfl⟩ := k; exact z1' (.inl i) hp
        · push Not at k; have := off n k; have hp' : H n ⬝ᵥ y = 0 := hp; linarith
      · by_cases k : l' = l
        · subst k; exact z1' (.inr r) hp
        · obtain ⟨i, hi⟩ : ∃ i, ∀ i', C.tri l i' ≠ C.tri l' i := by
            by_contra hc; push Not at hc; exact k (C.other hc)
          have a1 := P.elow (C := C) hT e0 l' r i h1
          have a2 := off _ hi
          rw [hp] at a1; linarith)
    exact z2 d hd
  · push Not at hE
    obtain ⟨cu, cf, u0, f0, hv⟩ := R.comp y h1
    have van : ∀ (z : EV (D + 2)), (∀ p : N, cutK C T H s e ka (.inl p) ⬝ᵥ y = 0 → cutK C T H s e ka (.inl p) ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y := fun z hz =>
      hx z (by rintro (p | ⟨l, r⟩) hp; exacts [hz p hp, absurd hp (hE l r)])
    have nu : ∀ (p : N) v, 0 ≤ cutK C T H s e ka (.inl p) ⬝ᵥ u v := fun n v => (R.un n v).1
    have nf : ∀ (p : N) v, 0 ≤ cutK C T H s e ka (.inl p) ⬝ᵥ f v := fun n v => (R.fn n v).1
    have zz : ∀ p : N, cutK C T H s e ka (.inl p) ⬝ᵥ y = 0 → (∀ v, cu v ≠ 0 → cutK C T H s e ka (.inl p) ⬝ᵥ u v = 0) ∧ ∀ b, cf b ≠ 0 → cutK C T H s e ka (.inl p) ⬝ᵥ f b = 0 := fun p hp => by
      rw [PT4.Dm.Rlz.val hv] at hp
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
      have q2 : capJ C H s e v ⬝ᵥ u v = d * (capJ C H s e v ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      rw [R.us] at q1
      rw [capJ_dot, R.us, Finset.sum_eq_zero fun m _ => (R.un _ v).2.2 ⟨m, rfl⟩] at q2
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
theorem farK (R : RlzJ C H s u f) (P : KbK δ H s ka) (S : SmJ C H s f e) (v : G) (y : EV (D + 2)) (y0 : y ≠ 0) (hh : capJ C H s e v ⬝ᵥ y ≤ 0)
    (hy : ∀ i, 0 ≤ cutK C T H s e ka (rrJ C v i) ⬝ᵥ y) :
    (∀ p, (∀ i, rrJ C v i ≠ p) → 0 < cutK C T H s e ka p ⬝ᵥ y) ∧ ∀ w, w ≠ v → 0 < capJ C H s e w ⬝ᵥ y := by
  obtain ⟨s0, h1, h3⟩ := S.nc v y y0 (fun m => hy (.inl m)) hh
  have e0 := S.e0
  have es : 0 < e * (s ⬝ᵥ y) := mul_pos e0 s0
  refine ⟨?_, fun w hw => ?_⟩
  · rintro (n | ⟨l, r⟩) hp
    · have := h3 n fun m k => hp (.inl m) (by rw [← k]; rfl)
      show 0 < H n ⬝ᵥ y; linarith
    · obtain ⟨i, hi⟩ : ∃ i, ∀ m, C.Hv v m ≠ C.tri l i := by
        by_contra k; push Not at k
        obtain ⟨a, ha⟩ : ∃ a, C.ed v a = l := by
          rcases C.only l v k with k | k <;> rw [k]
          exacts [C.at0 l, C.at1 l]
        exact hp (.inr (a, r)) (by rw [← ha]; rfl)
      have a1 := P.elow (C := C) hT e0 l r i h1
      have a2 := h3 _ hi
      linarith
  · obtain ⟨m, hm⟩ : ∃ m, ∀ m', C.Hv v m' ≠ C.Hv w m := by
      by_contra k; push Not at k; exact hw (C.inj w v k)
    have a1 := h3 _ hm
    have a2 : H (C.Hv w m) ⬝ᵥ y ≤ ∑ m, H (C.Hv w m) ⬝ᵥ y := Finset.single_le_sum (f := fun m => H (C.Hv w m) ⬝ᵥ y) (fun m _ => h1 _) (Finset.mem_univ m)
    rw [capJ_dot]; linarith

include hT in
theorem fzK (R : RlzJ C H s u f) (P : KbK δ H s ka) (S : SmJ C H s f e) (p : N ⊕ L × (Fin 3 ⊕ μ)) (b : B) :
    0 ≤ cutK C T H s e ka p ⬝ᵥ f b ∧ (cutK C T H s e ka p ⬝ᵥ f b = 0 ↔ zfJ C p b) := by
  rcases p with n | ⟨l, r⟩
  · exact R.fn n b
  · have hfn := fun n => (R.fn n b).1
    have a1 := S.nb l b
    have a2 := P.elowS (C := C) hT S.e0 l r hfn
    rw [R.fs, mul_one] at a2
    have : 0 < cutK C T H s e ka (.inr (l, r)) ⬝ᵥ f b := by
      have := S.e0; linarith
    exact ⟨this.le, iff_of_false this.ne' id⟩

include hT in
theorem k1K (R : RlzJ C H s u f) (P : KbK δ H s ka) (S : SmJ C H s f e) : ∀ y, (∀ p, 0 ≤ cutK C T H s e ka p ⬝ᵥ y) → (∀ v, 0 ≤ capJ C H s e v ⬝ᵥ y) →
    ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, capJ C H s e v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ cutK C T H s e ka (rrJ C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v := by
  classical
  intro y hA hh
  refine raysB (κ := (N ⊕ L × (Fin 3 ⊕ μ)) ⊕ G) (Sum.elim (cutK C T H s e ka) (capJ C H s e)) ?_
    (fun y => ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, capJ C H s e v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ cutK C T H s e ka (rrJ C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v)
    ?_ ?_ ?_ ?_ y (by rintro (p | v); exacts [hA p, hh v])
  · intro y hy
    by_contra y0
    have a1 : ∀ n, H n ⬝ᵥ y = 0 := fun n => hy (.inl (.inl n))
    have b1 := R.s_pos (fun n => (a1 n).ge) y0
    have b2 := R.s_pos (y := -y) (fun n => by rw [dotProduct_neg, a1, neg_zero]) (neg_ne_zero.2 y0)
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
    by_cases k : ∃ v, capJ C H s e v ⬝ᵥ y = 0
    · obtain ⟨v, hv⟩ := k
      refine ⟨0, Pi.single v y, fun _ => le_rfl, fun w => ?_, by simp⟩
      by_cases h : w = v
      · subst h; rw [Pi.single_eq_same]; exact ⟨hv, fun i => hy (.inl _)⟩
      · rw [Pi.single_eq_of_ne h]; simp
    · push Not at k
      obtain ⟨b, d, d0, h⟩ := extrK hT R P S y0 (fun p => hy (.inl p)) (fun v => lt_of_le_of_ne (hy (.inr v)) (k v).symm) fun z hz => hx z (by
        rintro (p | v) hp; exacts [hz p hp, absurd hp (k v)])
      refine ⟨Pi.single b d, 0, fun w => ?_, fun v => ⟨by simp, fun i => by simp⟩, ?_⟩
      · by_cases h : w = b
        · subst h; rw [Pi.single_eq_same]; exact d0
        · rw [Pi.single_eq_of_ne h]
      · rw [h, Finset.sum_eq_single b (fun w _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp)]; simp

end PT4.Kg

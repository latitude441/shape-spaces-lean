/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutStarA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.4 (a), the polytope K_y at one point y. Written from the Lean proof.

The vectors are the marked vertices and the vertices w(v,a) of the facets P_v. The forms are the facet forms of X_y, the cuts and the caps. By k1L each vector at which all forms are >= 0 is a sum of non-negative multiples of the marked vertices and of vectors on the caps, and a vector on the cap of v is a sum of non-negative multiples of the w(v,a). The signs come from fzL and farL. So this is a double description of a cone.
Each vertex is determined by its incidences: a marked vertex as a vertex of X_y, because all facets of X_y through it stay, and w(v,a) by the cap of v and by the forms of v. Each form is determined by its zeros (kf_gen): on each facet there is a point at which all other forms are positive. For a form that belongs to a vertex v take such a point on P_v and make a short step to the inner side of the cap (step). For a facet of X_y without a cut-off vertex use the marked vertices (cls).

=== STATEMENTS
* pol_K : Under the condition LcK let each P_v be a simple polytope whose facets are given by the forms of v and whose vertices are the vectors w(v,a), each one determined by its incidences. Then the marked vertices and the w(v,a), with the facet forms of X_y, the cuts and the cap forms, are a double description of the cone over one polytope K_y, and the table of the zeros is the expected one: only facet forms of X_y are 0 at a marked vertex, and at w(v,a) only the cap of v and forms that belong to v can be 0.
* kf_gen : If a form p of a cone has a zero at which all other forms are positive, except one that is >= 0, then each form that is 0 on the face p = 0 of the cone is a multiple of p.
-/

/-! # Nameless spaces: cut star b

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PL.N2.St

open PT4.Dm PT4.Jc

open PT4.Fdm (TabR)

section

variable {m : ℕ} {φ : Type} [Finite φ]

/-- positive forms stay positive on a short step -/
theorem step (F : φ → EV m) (z y : EV m) : ∃ t : ℝ, 0 < t ∧ ∀ p, 0 < F p ⬝ᵥ z → 0 < F p ⬝ᵥ (z + t • y) := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ p, 0 < F p ⬝ᵥ z → 0 < F p ⬝ᵥ (z + t • y) := eventually_all.2 fun p => by
    by_cases k : 0 < F p ⬝ᵥ z
    · have c : ContinuousAt (fun t : ℝ => F p ⬝ᵥ (z + t • y)) 0 := by simp only [dotProduct_add, dotProduct_smul]; fun_prop
      exact (c.eventually (lt_mem_nhds (by simpa using k))).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t q => absurd q k
  obtain ⟨t, a, b⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  exact ⟨t, b, a⟩

theorem prop_of {p q : EV m} (h : ∀ y, p ⬝ᵥ y = 0 → q ⬝ᵥ y = 0) : ∃ c : ℝ, q = c • p := by
  by_cases p0 : p = 0
  · exact ⟨0, by rw [zero_smul]; exact dotProduct_self_eq_zero.1 (h q (by rw [p0, zero_dotProduct]))⟩
  have pp : p ⬝ᵥ p ≠ 0 := fun k => p0 (dotProduct_self_eq_zero.1 k)
  refine ⟨(p ⬝ᵥ q) / (p ⬝ᵥ p), ?_⟩
  set c := (p ⬝ᵥ q) / (p ⬝ᵥ p) with hc
  have a : p ⬝ᵥ (q - c • p) = 0 := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, div_mul_cancel₀ _ pp, sub_self]
  have b := h _ a
  have : (q - c • p) ⬝ᵥ (q - c • p) = 0 := by rw [sub_dotProduct, b, smul_dotProduct, a, smul_zero, sub_zero]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)

/-- a form that is zero on a facet of a cone is a multiple of the form of the facet -/
theorem kf_gen (F : φ → EV m) (p p1 : φ) (q z : EV m) (z0 : F p ⬝ᵥ z = 0) (z1 : ∀ p', p' ≠ p → p' ≠ p1 → 0 < F p' ⬝ᵥ z) (z2 : 0 ≤ F p1 ⬝ᵥ z)
    (hq : ∀ y, (∀ p', 0 ≤ F p' ⬝ᵥ y) → F p ⬝ᵥ y = 0 → q ⬝ᵥ y = 0) : ∃ c : ℝ, q = c • F p := by
  have qz : q ⬝ᵥ z = 0 := hq z (fun p' => by
    by_cases a : p' = p
    · rw [a, z0]
    by_cases b : p' = p1
    · rw [b]; exact z2
    exact (z1 p' a b).le) z0
  have key : ∀ y, F p ⬝ᵥ y = 0 → 0 ≤ F p1 ⬝ᵥ y → q ⬝ᵥ y = 0 := fun y hy h1 => by
    obtain ⟨t, t0, ht⟩ := step F z y
    have := hq (z + t • y) (fun p' => by
      by_cases a : p' = p
      · rw [a, dotProduct_add, z0, dotProduct_smul, hy, smul_zero, add_zero]
      by_cases b : p' = p1
      · rw [b, dotProduct_add, dotProduct_smul]; exact add_nonneg z2 (mul_nonneg t0.le h1)
      exact (ht p' (z1 p' a b)).le) (by rw [dotProduct_add, z0, dotProduct_smul, hy, smul_zero, add_zero])
    rw [dotProduct_add, qz, zero_add, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left t0.ne'
  refine prop_of fun y hy => ?_
  rcases le_total 0 (F p1 ⬝ᵥ y) with k | k
  · exact key y hy k
  · have := key (-y) (by rw [dotProduct_neg, hy, neg_zero]) (by rw [dotProduct_neg]; linarith)
    rwa [dotProduct_neg, neg_eq_zero] at this

theorem zero_of {ι : Type} [Fintype ι] {X : ι → EV m} {c : ι → ℝ} (c0 : ∀ i, 0 ≤ c i) {g : EV m} (g0 : ∀ i, 0 ≤ g ⬝ᵥ X i) (h : g ⬝ᵥ ∑ i, c i • X i = 0) {i : ι} (hi : c i ≠ 0) : g ⬝ᵥ X i = 0 := by
  rw [dotProduct_sum] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 i) (g0 i)).1 h i (Finset.mem_univ i)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hi

end

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {ν : L → Type} [∀ l, Fintype (ν l)] {δ : ℝ}

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

variable {T : (l : L) → (Fin 3 ⊕ ν l) → Fin D → ℝ} {ka : (l : L) → (Fin 3 ⊕ ν l) → EV (D + 2)} {e : ℝ}

variable {V : G → Type} [∀ v, Fintype (V v)]

/-- the facet forms of `K_y`: the facets of `X_y`, the cuts, the caps `h_v` -/
def fK (C : CombJ D G N L B J) (T : (l : L) → (Fin 3 ⊕ ν l) → Fin D → ℝ) (H : N → EV (D + 2)) (s : EV (D + 2)) (e : ℝ) (ka : (l : L) → (Fin 3 ⊕ ν l) → EV (D + 2)) :
    (N ⊕ (Σ l : L, Fin 3 ⊕ ν l)) ⊕ G → EV (D + 2) := Sum.elim (cutD C T H s e ka) (capJ C H s e)

/-- the vertices of `K_y`: the vertices of `X_y` outside `V_0`, and the vertices `w v a` of the facets `P_v` -/
def xK (f : B → EV (D + 2)) (w : ∀ v, V v → EV (D + 2)) : B ⊕ (Σ v, V v) → EV (D + 2) := Sum.elim f fun p => w p.1 p.2

/-- the table of `K_y`; it contains no number of the point `y` -/
def ZK (C : CombJ D G N L B J) (inc : ∀ v, V v → Fin (D + 1) ⊕ (Σ a : J v, Fin 3 ⊕ ν (C.ed v a)) → Prop) : (N ⊕ (Σ l : L, Fin 3 ⊕ ν l)) ⊕ G → B ⊕ (Σ v, V v) → Prop
  | .inl p, .inl b => zfD C p b
  | .inl p, .inr x => ∃ i, rrD C x.1 i = p ∧ inc x.1 x.2 i
  | .inr _, .inl _ => False
  | .inr v, .inr x => v = x.1

/-- each facet form and each cut belongs to a corner, or it is a facet of `X_y` without a corner -/
theorem cls (C : CombJ D G N L B J) (p : N ⊕ (Σ l : L, Fin 3 ⊕ ν l)) : (∃ v i, rrD C v i = p) ∨ ∃ n, p = .inl n ∧ ∀ v m, C.Hv v m ≠ n := by
  rcases p with n | ⟨l, r⟩
  · by_cases k : ∃ v m, C.Hv v m = n
    · obtain ⟨v, m, rfl⟩ := k; exact .inl ⟨v, .inl m, rfl⟩
    · push Not at k; exact .inr ⟨n, rfl, k⟩
  · obtain ⟨a, ha⟩ := C.at0 l
    have k : ∀ (v : G) (a : J v), C.ed v a = l → ∃ v i, rrD C v i = .inr ⟨l, r⟩ := by
      clear ha a; rintro v a rfl; exact ⟨v, .inr ⟨a, r⟩, rfl⟩
    exact .inl (k _ a ha)

theorem pol_K [Nonempty L] (D1 : 1 ≤ D) (hT : ∀ l, TabR δ (T l)) (R : RlzJ C H s u f) (P : LcK C δ H s e ka) (S : SmJ C H s f e)
    {w : ∀ v, V v → EV (D + 2)} {inc : ∀ v, V v → Fin (D + 1) ⊕ (Σ a : J v, Fin 3 ⊕ ν (C.ed v a)) → Prop}
    (St : ∀ v, Star (capJ C H s e v) fun i => cutD C T H s e ka (rrD C v i))
    (tw : ∀ v a, w v a ≠ 0 ∧ capJ C H s e v ⬝ᵥ w v a = 0 ∧ ∀ i, 0 ≤ cutD C T H s e ka (rrD C v i) ⬝ᵥ w v a ∧ (cutD C T H s e ka (rrD C v i) ⬝ᵥ w v a = 0 ↔ inc v a i))
    (gw : ∀ v y, capJ C H s e v ⬝ᵥ y = 0 → (∀ i, 0 ≤ cutD C T H s e ka (rrD C v i) ⬝ᵥ y) → ∃ c : V v → ℝ, (∀ a, 0 ≤ c a) ∧ y = ∑ a, c a • w v a)
    (ac : ∀ v a a', (∀ i, inc v a i → inc v a' i) → a = a') :
    Pol (xK f w) (fK C T H s e ka) ∧ ∀ p x, fK C T H s e ka p ⬝ᵥ xK f w x = 0 ↔ ZK C inc p x := by
  classical
  have far := fun v y y0 hh hy => farL hT R P S v y y0 (le_of_eq hh) hy
  have fh := fun v b => S.fh R v b
  -- the table with signs
  have sg : ∀ p x, 0 ≤ fK C T H s e ka p ⬝ᵥ xK f w x ∧ (fK C T H s e ka p ⬝ᵥ xK f w x = 0 ↔ ZK C inc p x) := by
    rintro (p | v) (b | ⟨v', a⟩)
    · exact fzL hT R P S p b
    · obtain ⟨w0, wh, wt⟩ := tw v' a
      show 0 ≤ cutD C T H s e ka p ⬝ᵥ w v' a ∧ (cutD C T H s e ka p ⬝ᵥ w v' a = 0 ↔ ∃ i, rrD C v' i = p ∧ inc v' a i)
      by_cases k : ∃ i, rrD C v' i = p
      · obtain ⟨i, rfl⟩ := k
        refine ⟨(wt i).1, fun h => ⟨i, rfl, (wt i).2.1 h⟩, ?_⟩
        rintro ⟨i', e', h⟩; rw [← e']; exact (wt i').2.2 h
      · push Not at k
        have := (far v' _ w0 wh fun i => (wt i).1).1 p k
        exact ⟨this.le, fun h => absurd h this.ne', by rintro ⟨i, h, -⟩; exact absurd h (k i)⟩
    · exact ⟨(fh v b).le, iff_of_false (fh v b).ne' id⟩
    · obtain ⟨w0, wh, wt⟩ := tw v' a
      show 0 ≤ capJ C H s e v ⬝ᵥ w v' a ∧ (capJ C H s e v ⬝ᵥ w v' a = 0 ↔ v = v')
      by_cases k : v = v'
      · subst k; exact ⟨wh.ge, fun _ => rfl, fun _ => wh⟩
      · have := (far v' _ w0 wh fun i => (wt i).1).2 v k
        exact ⟨this.le, fun h => absurd h this.ne', fun h => absurd h k⟩
  -- a point inside P_v
  have two : ∀ v (i : Fin (D + 1) ⊕ (Σ a : J v, Fin 3 ⊕ ν (C.ed v a))), ∃ i', i' ≠ i := fun v i => by
    by_cases k : i = .inl 0
    · exact ⟨.inl (Fin.last D), fun q => by rw [k] at q; have := congrArg Fin.val (Sum.inl_injective q); simp at this; omega⟩
    · exact ⟨.inl 0, fun q => k q.symm⟩
  have inn : ∀ v, ∃ q, q ≠ 0 ∧ capJ C H s e v ⬝ᵥ q = 0 ∧ ∀ i, 0 < cutD C T H s e ka (rrD C v i) ⬝ᵥ q := fun v => by
    choose z z0 z1 z2 using (St v).fac
    have pos : ∀ i, 0 < cutD C T H s e ka (rrD C v i) ⬝ᵥ ∑ j, z j := fun i => by
      obtain ⟨j, hj⟩ := two v i
      rw [dotProduct_sum]
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, z2 j i hj.symm⟩
      by_cases q : i = k
      · rw [q]; exact (z1 k).ge
      · exact (z2 k i q).le
    refine ⟨∑ j, z j, fun k => ?_, by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun j _ => z0 j, pos⟩
    have := pos (.inl 0); rw [k, dotProduct_zero] at this; exact lt_irrefl _ this
  choose q q0 qh qp using inn
  have qA : ∀ v p, p ≠ .inr v → 0 < fK C T H s e ka p ⬝ᵥ q v := by
    rintro v (p | v') hp
    · by_cases k : ∃ i, rrD C v i = p
      · obtain ⟨i, rfl⟩ := k; exact qp v i
      · push Not at k; exact (far v _ (q0 v) (qh v) fun i => (qp v i).le).1 p k
    · exact (far v _ (q0 v) (qh v) fun i => (qp v i).le).2 v' fun k => hp (by rw [k])
  -- a point inside the facet p of P_v
  have fac : ∀ v i, ∃ z, z ≠ 0 ∧ capJ C H s e v ⬝ᵥ z = 0 ∧ fK C T H s e ka (.inl (rrD C v i)) ⬝ᵥ z = 0 ∧ ∀ p, p ≠ .inl (rrD C v i) → p ≠ .inr v → 0 < fK C T H s e ka p ⬝ᵥ z := fun v i => by
    obtain ⟨z, z0, z1, z2⟩ := (St v).fac i
    have nn : ∀ i', 0 ≤ cutD C T H s e ka (rrD C v i') ⬝ᵥ z := fun i' => by
      by_cases k : i' = i
      · rw [k]; exact z1.ge
      · exact (z2 i' k).le
    have zn : z ≠ 0 := fun k => by obtain ⟨j, hj⟩ := two v i; have := z2 j hj; rw [k, dotProduct_zero] at this; exact lt_irrefl _ this
    refine ⟨z, zn, z0, z1, ?_⟩
    rintro (p | v') h1 h2
    · by_cases k : ∃ i', rrD C v i' = p
      · obtain ⟨i', rfl⟩ := k; exact z2 i' fun k => h1 (by rw [k])
      · push Not at k; exact (far v z zn z0 nn).1 p k
    · exact (far v z zn z0 nn).2 v' fun k => h2 (by rw [k])
  have comp : ∀ y, (∀ p, 0 ≤ fK C T H s e ka p ⬝ᵥ y) → ∃ c : B ⊕ (Σ v, V v) → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • xK f w i := fun y hy => by
    obtain ⟨a, z, a0, hz, e1⟩ := k1L hT R P S y (fun p => hy (.inl p)) fun v => hy (.inr v)
    choose c c0 hc using fun v => gw v (z v) (hz v).1 (hz v).2
    refine ⟨Sum.elim a fun p => c p.1 p.2, by rintro (b | p); exacts [a0 b, c0 _ _], ?_⟩
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, e1]
    exact congrArg _ (Finset.sum_congr rfl fun v _ => hc v)
  obtain ⟨l0⟩ := ‹Nonempty L›
  have nz : ∀ p, ∃ x, 0 < fK C T H s e ka p ⬝ᵥ xK f w x := fun p => by
    obtain ⟨v, hv⟩ : ∃ v, p ≠ .inr v := by
      by_cases k : p = .inr (C.e0 l0)
      · exact ⟨C.e1 l0, fun q => C.ne l0 (Sum.inr_injective (k.symm.trans q))⟩
      · exact ⟨_, k⟩
    have h1 := qA v p hv
    obtain ⟨c, c0, hc⟩ := gw v (q v) (qh v) fun i => (qp v i).le
    rw [hc, dotProduct_sum] at h1
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    rw [dotProduct_smul] at ha
    exact ⟨.inr ⟨v, a⟩, lt_of_le_of_ne (sg p (.inr ⟨v, a⟩)).1 (right_ne_zero_of_mul ha).symm⟩
  refine ⟨⟨fun p x => (sg p x).1, ⟨s, ?_⟩, nz, ?_, ?_, ?_, ?_, comp⟩, fun p x => (sg p x).2⟩
  · rintro (b | ⟨v, a⟩)
    · show 0 < s ⬝ᵥ f b; rw [R.fs]; exact one_pos
    · obtain ⟨w0, wh, wt⟩ := tw v a
      exact (S.nc v (w v a) w0 (fun m => (wt (.inl m)).1) wh.le).1
  · rintro (b | ⟨v, a⟩) z hz
    · exact R.fk b z fun n hn _ => hz (.inl (.inl n)) ((R.fn n b).2.2 hn)
    · obtain ⟨w0, wh, wt⟩ := tw v a
      have zh : capJ C H s e v ⬝ᵥ z = 0 := hz (.inr v) wh
      have zi : ∀ i, inc v a i → cutD C T H s e ka (rrD C v i) ⬝ᵥ z = 0 := fun i hi => hz (.inl (rrD C v i)) ((wt i).2.2 hi)
      obtain ⟨t, t0, ht⟩ := step (fun i => cutD C T H s e ka (rrD C v i)) (w v a) z
      obtain ⟨c, c0, hc⟩ := gw v (w v a + t • z) (by rw [dotProduct_add, wh, dotProduct_smul, zh, smul_zero, add_zero]) fun i => by
        by_cases k : inc v a i
        · rw [dotProduct_add, (wt i).2.2 k, dotProduct_smul, zi i k, smul_zero, add_zero]
        · exact (ht i (lt_of_le_of_ne (wt i).1 fun q => k ((wt i).2.1 q.symm))).le
      have one : ∀ a', a' ≠ a → c a' = 0 := fun a' h => by
        by_contra k
        refine h (ac v a a' fun i hi => ((tw v a').2.2 i).2.1 (zero_of c0 (fun a' => ((tw v a').2.2 i).1) ?_ k)).symm
        rw [← hc, dotProduct_add, (wt i).2.2 hi, dotProduct_smul, zi i hi, smul_zero, add_zero]
      rw [Finset.sum_eq_single a (fun a' _ h => by rw [one a' h, zero_smul]) (by simp)] at hc
      refine ⟨t⁻¹ * (c a - 1), ?_⟩
      show z = _ • w v a
      have : t • z = (c a - 1) • w v a := by rw [sub_smul, one_smul, ← hc]; abel
      rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
  · -- the facets
    intro p g hg
    have hq : ∀ y, (∀ p', 0 ≤ fK C T H s e ka p' ⬝ᵥ y) → fK C T H s e ka p ⬝ᵥ y = 0 → g ⬝ᵥ y = 0 := fun y hy h0 => by
      obtain ⟨c, c0, rfl⟩ := comp y hy
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases k : c x = 0
      · rw [k, zero_smul, dotProduct_zero]
      · rw [dotProduct_smul, hg x (zero_of c0 (fun x => (sg p x).1) h0 k), smul_zero]
    rcases p with p | v
    · rcases cls C p with ⟨v, i, rfl⟩ | ⟨n, rfl, hn⟩
      · obtain ⟨z, -, z0, z1, z2⟩ := fac v i
        exact kf_gen (fK C T H s e ka) _ (.inr v) g z z1 z2 (show 0 ≤ capJ C H s e v ⬝ᵥ z from z0.ge) hq
      · exact R.k0 n hn g fun b hb => hg (.inl b) ((R.fn n b).2.2 hb)
    · exact kf_gen (fK C T H s e ka) (.inr v) (.inr v) g (q v) (qh v) (fun p' h _ => qA v p' h) (show 0 ≤ capJ C H s e v ⬝ᵥ q v from (qh v).ge) hq
  · -- different vertices
    intro x x' c hc
    have zz : ∀ p, fK C T H s e ka p ⬝ᵥ xK f w x = 0 → fK C T H s e ka p ⬝ᵥ xK f w x' = 0 := fun p h => by rw [hc, dotProduct_smul, h, smul_zero]
    have z2 : ∀ p, ZK C inc p x → ZK C inc p x' := fun p h => (sg p x').2.1 (zz p ((sg p x).2.2 h))
    rcases x with b | ⟨v, a⟩
    · rcases x' with b' | ⟨v', a'⟩
      · exact congrArg _ (C.fi b b' fun n hn => z2 (.inl (.inl n)) hn)
      · exfalso
        obtain ⟨w0, wh, -⟩ := tw v' a'
        have hc : w v' a' = c • f b := hc
        rw [hc, dotProduct_smul, smul_eq_mul] at wh
        have := (mul_eq_zero.1 wh).resolve_right (fh v' b).ne'
        exact w0 (by rw [hc, this, zero_smul])
    · rcases x' with b' | ⟨v', a'⟩
      · exact absurd (z2 (.inr v) rfl) id
      · obtain rfl : v = v' := z2 (.inr v) rfl
        refine congrArg _ (congrArg _ (ac v a a' fun i hi => ?_).symm)
        exact ((tw v a').2.2 i).2.1 (zz (.inl (rrD C v i)) (((tw v a).2.2 i).2.2 hi))
  · -- different facets
    intro p p' c hc
    by_contra ne
    have no : ∀ z, fK C T H s e ka p' ⬝ᵥ z = c * (fK C T H s e ka p ⬝ᵥ z) := fun z => by rw [hc, smul_dotProduct, smul_eq_mul]
    have A1 : ∀ z, fK C T H s e ka p ⬝ᵥ z = 0 → 0 < fK C T H s e ka p' ⬝ᵥ z → False := fun z h1 h2 => by rw [no, h1, mul_zero] at h2; exact lt_irrefl _ h2
    have A2 : ∀ z, fK C T H s e ka p' ⬝ᵥ z = 0 → 0 < fK C T H s e ka p ⬝ᵥ z → False := fun z h1 h2 => by
      rw [no] at h1
      obtain ⟨x, hx⟩ := nz p'
      rw [no, (mul_eq_zero.1 h1).resolve_right h2.ne', zero_mul] at hx; exact lt_irrefl _ hx
    rcases p with p | v
    · rcases cls C p with ⟨v, i, rfl⟩ | ⟨n, rfl, hn⟩
      · obtain ⟨z, -, z0, z1, z2⟩ := fac v i
        by_cases k : p' = .inr v
        · subst k; exact A2 (q v) (qh v) (qA v _ (by simp))
        · exact A1 z z1 (z2 p' ne k)
      · rcases p' with p' | v'
        · rcases cls C p' with ⟨v, i, rfl⟩ | ⟨n', rfl, hn'⟩
          · obtain ⟨z, -, z0, z1, z2⟩ := fac v i
            exact A2 z z1 (z2 _ (Ne.symm ne) (by simp))
          · exact ne (by rw [R.jn n n' c hc])
        · exact A2 (q v') (qh v') (qA v' _ (by simp))
    · exact A1 (q v) (qh v) (qA v p' ne)

end PL.N2.St

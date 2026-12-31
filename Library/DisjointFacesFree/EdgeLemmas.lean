/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DisjointFacesFree.Onecut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Edges and connectivity of a polytope cone.

Notes on the statements. No cited theorem.

=== STATEMENTS
* edge_in, edge_span, conn_in, card_li : Edges and connectivity of a polytope cone.
* sepV : Two vertices are separated by a facet
* lift_v : Add a large multiple of a vertex
* low : a vertex with phi > 0 on the facets through v on which z is 0
-/

/-! # Disjoint faces free: edge lemmas

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.NocE

open PT4.Dm PT4.Jq

open PT4.Jl (ext3 tight Pol.sw)

/-- the vertices on all facets of T -/
def On {W Φ : Type} (Z : Φ → W → Prop) (T : Set Φ) (v : W) : Prop := ∀ f ∈ T, Z f v

/-- an edge -/
def Ed {W Φ : Type} (Z : Φ → W → Prop) (u v : W) : Prop := u ≠ v ∧ ∀ w, (∀ f, Z f u → Z f v → Z f w) → w = u ∨ w = v

theorem Ed.symm {W Φ : Type} {Z : Φ → W → Prop} {u v : W} (h : Ed Z u v) : Ed Z v u := ⟨h.1.symm, fun w hw => (h.2 w fun f a b => hw f b a).symm⟩

section

variable {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop}

theorem gtP (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {f w} (h : ¬ Z f w) : 0 < l f ⬝ᵥ x w := lt_of_le_of_ne (P.nn f w) fun q => h ((tb f w).1 q.symm)

/-- two vertices are separated by a facet -/
theorem sepV (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {v w : W} (h : w ≠ v) : ∃ f, Z f v ∧ ¬ Z f w := by
  by_contra k; push Not at k
  obtain ⟨c, hc⟩ := P.kv v (x w) fun f hf => (tb f w).2 (k f ((tb f v).1 hf))
  exact h (P.iv v w c hc)

/-- add a large multiple of a vertex -/
theorem lift_v (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (v : W) {z : EV n} (hz : ∀ f, Z f v → 0 ≤ l f ⬝ᵥ z) : ∃ M : ℝ, ∀ f, 0 ≤ l f ⬝ᵥ (z + M • x v) := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun f => -(l f ⬝ᵥ z) / (l f ⬝ᵥ x v)).bddAbove
  refine ⟨N, fun f => ?_⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  by_cases q : Z f v
  · rw [(tb f v).2 q, mul_zero, add_zero]; exact hz f q
  · have := hN ⟨f, rfl⟩
    simp only [div_le_iff₀ (gtP P tb q)] at this
    linarith

/-- a vertex with phi > 0 on the facets through v on which z is 0 -/
theorem low (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {v : W} {z φ : EV n} (hv : φ ⬝ᵥ x v = 0) (hz : ∀ f, Z f v → 0 ≤ l f ⬝ᵥ z) (h : 0 < φ ⬝ᵥ z) : ∃ i, 0 < φ ⬝ᵥ x i ∧ ∀ f, Z f v → l f ⬝ᵥ z = 0 → Z f i := by
  obtain ⟨M, hM⟩ := lift_v P tb v hz
  obtain ⟨c, c0, hc⟩ := P.comp _ hM
  have h1 : 0 < φ ⬝ᵥ (z + M • x v) := by rw [dotProduct_add, dotProduct_smul, hv, smul_zero, add_zero]; exact h
  rw [hc, dotProduct_sum] at h1
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ)) (g := fun i => φ ⬝ᵥ c i • x i) (by simpa using h1)
  simp only [dotProduct_smul, smul_eq_mul] at hi
  have ci : 0 < c i := lt_of_le_of_ne (c0 i) fun q => by rw [← q, zero_mul] at hi; exact lt_irrefl _ hi
  refine ⟨i, (mul_pos_iff_of_pos_left ci).1 hi, fun f hf h0 => (tb f i).1 (tight P c0 hc ?_ ci)⟩
  rw [dotProduct_add, h0, dotProduct_smul, (tb f v).2 hf, smul_zero, add_zero]

theorem edge_in (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {v : W} {φ : EV n} (hv : φ ⬝ᵥ x v = 0) : ∀ (N : ℕ) (T : Set Φ), Nat.card {w // On Z T w} ≤ N → On Z T v → ∀ w, On Z T w → 0 < φ ⬝ᵥ x w →
    ∃ v', On Z T v' ∧ Ed Z v v' ∧ 0 < φ ⬝ᵥ x v' := by
  classical
  intro N
  induction N with
  | zero =>
    intro T hT vT
    have : Nonempty {w // On Z T w} := ⟨⟨v, vT⟩⟩
    exact absurd (Nat.card_pos (α := {w // On Z T w})) (by omega)
  | succ N ih =>
  intro T hT vT w wT hw
  by_cases e : Ed Z v w
  · exact ⟨w, wT, e, hw⟩
  have wv : v ≠ w := fun q => by rw [← q, hv] at hw; exact lt_irrefl _ hw
  obtain ⟨u, hu, u1, u2⟩ : ∃ u, (∀ f, Z f v → Z f w → Z f u) ∧ u ≠ v ∧ u ≠ w := by
    by_contra k; push Not at k
    exact e ⟨wv, fun u hu => by by_contra q; push Not at q; exact q.2 (k u hu q.1)⟩
  have uT : On Z T u := fun f hf => hu f (vT f hf) (wT f hf)
  -- down to a facet f0 through v that does not contain some vertex j of the face
  have dn : ∀ f0, Z f0 v → ∀ j, On Z T j → ¬ Z f0 j → ∀ i, 0 < φ ⬝ᵥ x i → (∀ f ∈ insert f0 T, Z f i) → ∃ v', On Z T v' ∧ Ed Z v v' ∧ 0 < φ ⬝ᵥ x v' := fun f0 hf0 j jT hj i hi iT => by
    obtain ⟨v', a, b, c⟩ := ih (insert f0 T) (by
      have : Nat.card {w // On Z (insert f0 T) w} < Nat.card {w // On Z T w} := by
        refine (Nat.card_le_card_of_injective (fun a : {w // On Z (insert f0 T) w} => (⟨⟨a.1, fun f hf => a.2 f (.inr hf)⟩, fun q => hj (by have q : a.1 = j := congrArg Subtype.val q; rw [← q]; exact a.2 f0 (.inl rfl))⟩ : {b : {w // On Z T w} // b ≠ ⟨j, jT⟩})) fun a b q => Subtype.ext (congrArg (fun z : {b : {w // On Z T w} // b ≠ ⟨j, jT⟩} => z.1.1) q)).trans_lt ?_
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := ⟨j, jT⟩) fun q => q rfl
      omega) (by rintro f (rfl | hf); exacts [hf0, vT f hf]) i iT hi
    exact ⟨v', fun f hf => a f (.inr hf), b, c⟩
  have try1 : ∀ w u, On Z T w → On Z T u → (∀ f, Z f v → Z f w → Z f u) → u ≠ v → ∃ s : ℝ, 0 < s ∧ (∀ f, Z f v → 0 ≤ l f ⬝ᵥ (x w - s • x u)) ∧ (0 < φ ⬝ᵥ (x w - s • x u) → ∃ v', On Z T v' ∧ Ed Z v v' ∧ 0 < φ ⬝ᵥ x v') := fun w u wT uT hu u1 => by
    obtain ⟨g, g1, g2⟩ := sepV P tb u1
    obtain ⟨s, s0, h1, ⟨f0, hf0⟩, h2, h3⟩ := step (P := {f // Z f v}) (a := fun f => l f.1 ⬝ᵥ x w) (b := fun f => l f.1 ⬝ᵥ x u) (fun f => P.nn _ _) (fun f h => gtP P tb fun q => h.ne' ((tb _ _).2 (hu _ f.2 q))) ⟨⟨g, g1⟩, gtP P tb g2⟩
    have ev : ∀ f, l f ⬝ᵥ (x w - s • x u) = l f ⬝ᵥ x w - s * (l f ⬝ᵥ x u) := fun f => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    refine ⟨s, s0, fun f hf => by rw [ev]; exact h1 ⟨f, hf⟩, fun hp => ?_⟩
    obtain ⟨i, i1, i2⟩ := low P tb hv (fun f hf => by rw [ev]; exact h1 ⟨f, hf⟩) hp
    refine dn f0 hf0 u uT (fun q => h2.ne' ((tb _ _).2 q)) i i1 ?_
    rintro f (rfl | hf)
    · exact i2 _ hf0 (by rw [ev]; exact h3)
    · exact i2 _ (vT f hf) (by rw [ev, (tb f w).2 (wT f hf), (tb f u).2 (uT f hf)]; ring)
  obtain ⟨s, s0, h1, h2⟩ := try1 w u wT uT hu u1
  by_cases k : 0 < φ ⬝ᵥ (x w - s • x u)
  · exact h2 k
  have ev : ∀ (ψ : EV n) (s : ℝ) (a b : W), ψ ⬝ᵥ (x a - s • x b) = ψ ⬝ᵥ x a - s * (ψ ⬝ᵥ x b) := fun ψ s a b => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [ev] at k; push Not at k
  have bu : 0 < φ ⬝ᵥ x u := by by_contra q; push Not at q; nlinarith
  by_cases hs : ∀ f, Z f v → Z f u → Z f w
  swap
  · push Not at hs
    obtain ⟨f0, f1, f2, f3⟩ := hs
    exact dn f0 f1 w wT f3 u bu (by rintro f (rfl | hf); exacts [f2, uT f hf])
  obtain ⟨t, t0, h3, h4⟩ := try1 u w uT wT hs wv.symm
  by_cases k' : 0 < φ ⬝ᵥ (x u - t • x w)
  · exact h4 k'
  exfalso
  rw [ev] at k'; push Not at k'
  have st : 1 ≤ s * t := by
    have a : φ ⬝ᵥ x w ≤ (s * t) * (φ ⬝ᵥ x w) := by nlinarith
    exact (le_mul_iff_one_le_left hw).1 a
  obtain ⟨c, hc⟩ := P.kv v (x w - s • x u) fun f hf => by
    have hf := (tb f v).1 hf
    have a := h1 f hf; have b := h3 f hf
    rw [ev] at a b ⊢
    have c := P.nn f w; have d := P.nn f u
    nlinarith [mul_nonneg s0.le b, mul_nonneg (sub_nonneg.2 st) c]
  refine ext3 P (v := v) (w := u) (t := w) u1 wv.symm u2.symm c s ?_
  rw [← hc]; abel

/-- the common zeros of the facets through an edge -/
theorem edge_span (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {q w : W} (e : Ed Z q w) {z : EV n} (hz : ∀ f, Z f q → Z f w → l f ⬝ᵥ z = 0) : ∃ a b : ℝ, z = a • x q + b • x w := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun f => -(l f ⬝ᵥ z) / (l f ⬝ᵥ (x q + x w))).bddAbove
  have key : ∀ f, 0 ≤ l f ⬝ᵥ (z + N • (x q + x w)) := fun f => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a := P.nn f q; have b := P.nn f w
    have c : l f ⬝ᵥ (x q + x w) = l f ⬝ᵥ x q + l f ⬝ᵥ x w := dotProduct_add _ _ _
    rcases (add_nonneg a b).eq_or_lt with k | k
    · rw [c, ← k, mul_zero, add_zero, hz f ((tb _ _).1 (by linarith)) ((tb _ _).1 (by linarith))]
    · have := hN ⟨f, rfl⟩
      simp only [c, div_le_iff₀ k] at this
      rw [c]; linarith
  obtain ⟨c, c0, hc⟩ := P.comp _ key
  classical
  have s : ∑ i, c i • x i = c q • x q + c w • x w := by
    refine Fintype.sum_eq_add q w e.1 fun i hi => ?_
    by_cases k : c i = 0
    · rw [k, zero_smul]
    · exfalso
      rcases e.2 i fun f a b => (tb f i).1 (tight P c0 hc (by rw [dotProduct_add, hz f a b, dotProduct_smul, dotProduct_add, (tb _ _).2 a, (tb _ _).2 b]; simp) (lt_of_le_of_ne (c0 i) (Ne.symm k))) with q | q
      exacts [hi.1 q, hi.2 q]
  refine ⟨c q - N, c w - N, ?_⟩
  have : z = c q • x q + c w • x w - N • (x q + x w) := by rw [← s, ← hc, add_sub_cancel_right]
  rw [this]; module

/-- a step inside a face, both ends with z > 0 -/
def StepIn (x : W → EV n) (Z : Φ → W → Prop) (T : Set Φ) (z : EV n) (a b : W) : Prop := Ed Z a b ∧ (On Z T a ∧ 0 < z ⬝ᵥ x a) ∧ On Z T b ∧ 0 < z ⬝ᵥ x b

theorem conn_in (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (T : Set Φ) (z : EV n) {v w : W} (vT : On Z T v) (wT : On Z T w) (hv : 0 < z ⬝ᵥ x v) (hw : 0 < z ⬝ᵥ x w) : Relation.ReflTransGen (StepIn x Z T z) v w := by
  classical
  let u : EV n := ∑ f, if Z f w then l f else 0
  have ue : ∀ i, u ⬝ᵥ x i = ∑ f, if Z f w then l f ⬝ᵥ x i else 0 := fun i => by
    show (∑ f, _) ⬝ᵥ _ = _
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]
  have u0 : u ⬝ᵥ x w = 0 := by rw [ue]; exact Finset.sum_eq_zero fun f _ => by split_ifs with q; exacts [(tb _ _).2 q, rfl]
  have un : ∀ i, 0 ≤ u ⬝ᵥ x i := fun i => by rw [ue]; exact Finset.sum_nonneg fun f _ => by split_ifs; exacts [P.nn _ _, le_rfl]
  have u1 : ∀ i, i ≠ w → 0 < u ⬝ᵥ x i := fun i hi => by
    obtain ⟨f, f1, f2⟩ := sepV P tb hi
    rw [ue]; exact Finset.sum_pos' (fun f _ => by split_ifs; exacts [P.nn _ _, le_rfl]) ⟨f, Finset.mem_univ f, by rw [ite_eq_left f1]; exact gtP P tb f2⟩
  suffices H : ∀ N : ℕ, ∀ v, (Finset.univ.filter fun i => 0 < z ⬝ᵥ x i ∧ (u ⬝ᵥ x i) * (z ⬝ᵥ x v) < (u ⬝ᵥ x v) * (z ⬝ᵥ x i)).card = N → On Z T v → 0 < z ⬝ᵥ x v → Relation.ReflTransGen (StepIn x Z T z) v w from H _ v rfl vT hv
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hN vT hv
  by_cases e : v = w
  · rw [e]
  have ev : ∀ i, ((u ⬝ᵥ x v) • z - (z ⬝ᵥ x v) • u) ⬝ᵥ x i = (u ⬝ᵥ x v) * (z ⬝ᵥ x i) - (z ⬝ᵥ x v) * (u ⬝ᵥ x i) := fun i => by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  obtain ⟨v', a, b, c⟩ := edge_in P tb (φ := (u ⬝ᵥ x v) • z - (z ⬝ᵥ x v) • u) (by rw [ev]; ring) _ T le_rfl vT w wT (by rw [ev, u0, mul_zero, sub_zero]; exact mul_pos (u1 v e) hw)
  rw [ev] at c
  have hv' : 0 < z ⬝ᵥ x v' := by
    by_contra q; push Not at q
    nlinarith [mul_nonneg hv.le (un v'), u1 v e]
  refine .head ⟨b, ⟨vT, hv⟩, a, hv'⟩ (ih _ ?_ v' rfl a hv')
  rw [← hN]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨v', ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have h1 := mul_lt_mul_of_pos_right hi.2 hv
    have h2 : (z ⬝ᵥ x v) * (u ⬝ᵥ x v') * (z ⬝ᵥ x i) < (u ⬝ᵥ x v) * (z ⬝ᵥ x v') * (z ⬝ᵥ x i) := mul_lt_mul_of_pos_right (by linarith) hi.1
    have : (u ⬝ᵥ x i * z ⬝ᵥ x v) * z ⬝ᵥ x v' < (u ⬝ᵥ x v * z ⬝ᵥ x i) * z ⬝ᵥ x v' := by nlinarith
    exact lt_of_mul_lt_mul_right this hv'.le
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv', by linarith⟩
  · simp

/-- the forms at a vertex, if independent, are n - 1 -/
theorem card_li {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (q : W) (li : LinearIndependent ℝ fun f : {f | Z f q} => l f.1) : Nat.card {f // Z f q} + 1 = n := by
  classical
  let A : Matrix {f // Z f q} (Fin n) ℝ := Matrix.of fun f => l f.1
  have r : A.rank = Fintype.card {f // Z f q} := LinearIndependent.rank_matrix li
  have h3 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h1 : LinearMap.ker A.mulVecLin = Submodule.span ℝ {x q} := by
    refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))
    · obtain ⟨c, hc⟩ := P.kv q z fun f hf => congrFun hz ⟨f, (tb f q).1 hf⟩
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    · exact funext fun f => (tb f.1 q).2 f.2
  rw [h1, finrank_span_singleton (show x q ≠ 0 from fun k => by obtain ⟨p, hp⟩ := P.pos; have := hp q; rw [k, dotProduct_zero] at this; exact lt_irrefl _ this), Module.finrank_fin_fun] at h3
  rw [Nat.card_eq_fintype_card, ← r]; exact h3

end

end PT4.NocE

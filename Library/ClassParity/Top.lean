/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. Only topology of the line and of the plane is used.

locMax_countable. The value at a local maximum is the largest value of the function on some set of a countable base of the topology, and this set determines the value. So there are countably many such values. For the minima use the negative of the function.
cross_odd. Induction on the number of the points x in [a,b] with h(x) = v. Let z be the last one. The sign of h - v is constant between two neighbouring points and after z. It changes at z, because v is not the value at a local extremum. At the start h is below v and at the end above v, so the number of changes is odd.
star_thin. Suppose that a plane embeds into a star. Take away the points that go to the centre; at most one point does. The plane without one point or without two points is connected. The star without the centre has a continuous injective map to the line: a point on the leg i with the coordinate z_i goes to i + z_i. So the image of the punctured plane is an interval. Take three points of it and remove the point that goes to the middle value. The rest of the plane is still connected, and its image is not an interval. This is a contradiction.

=== STATEMENTS
* locMax_countable : A function from R to R, of any kind, has only countably many values at local maxima.
* locMin_countable : A function from R to R, of any kind, has only countably many values at local minima.
* cross_odd : Let h be a continuous function on R, a <= b, h(a) < v < h(b), let v not be the value of h at a local maximum or at a local minimum, and let the set of the x in [a,b] with h(x) = v be finite. Then this set has an odd number of points.
* star_thin : There is no continuous injective map from R^2 to the star with k half-open legs, which is the set of the z in R^k with 0 <= z_i < 1 for all i and z_i z_j = 0 for i not equal to j.
-/

/-! # Class parity: top

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Spc

open Set Topology Filter

/-! ## 1. Values of local extrema -/
theorem locMax_countable (h : ℝ → ℝ) : {v | ∃ x, h x = v ∧ IsLocalMax h x}.Countable := by
  have hb := TopologicalSpace.isBasis_countableBasis ℝ
  refine (Set.Countable.biUnion (TopologicalSpace.countable_countableBasis ℝ) (t := fun B _ => {v | IsGreatest (h '' B) v}) fun B _ => (Set.Subsingleton.countable fun a ha b hb => ha.unique hb)).mono ?_
  rintro v ⟨x, rfl, hx⟩
  obtain ⟨B, hB, hxB, hs⟩ := hb.mem_nhds_iff.1 hx
  exact mem_biUnion hB ⟨⟨x, hxB, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hs hy⟩

theorem locMin_countable (h : ℝ → ℝ) : {v | ∃ x, h x = v ∧ IsLocalMin h x}.Countable := by
  refine ((locMax_countable fun x => - h x).image fun v => -v).mono ?_
  rintro v ⟨x, rfl, hx⟩
  exact ⟨- h x, ⟨x, rfl, hx.neg⟩, by simp⟩

/-! ## 2. The number of crossings -/
/-- no zero on [a,b]: the sign at the ends is the same -/
theorem sign_const {h : ℝ → ℝ} (hc : Continuous h) {a b : ℝ} (hab : a ≤ b) (hz : ∀ x ∈ Icc a b, h x ≠ 0) : 0 < h a ↔ 0 < h b := by
  constructor
  · intro k
    by_contra q
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc' hab hc.continuousOn (show (0 : ℝ) ∈ Icc (h b) (h a) from ⟨not_lt.1 q, k.le⟩)
    exact hz x hx e
  · intro k
    by_contra q
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab hc.continuousOn (show (0 : ℝ) ∈ Icc (h a) (h b) from ⟨not_lt.1 q, k.le⟩)
    exact hz x hx e

theorem cross_aux {h : ℝ → ℝ} (hc : Continuous h) (hM : ∀ x, h x = 0 → ¬ IsLocalMax h x) (hm : ∀ x, h x = 0 → ¬ IsLocalMin h x) :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b → h a ≠ 0 → h b ≠ 0 → ∀ Z : Finset ℝ, (∀ x, x ∈ Z ↔ x ∈ Icc a b ∧ h x = 0) → Z.card = n → (Even n ↔ (0 < h a ↔ 0 < h b)) := by
  intro n
  induction n with
  | zero =>
    intro a b hab ha hb Z hZ hn
    have : Z = ∅ := Finset.card_eq_zero.1 hn
    subst this
    have := sign_const hc hab fun x hx e => by simpa using (hZ x).2 ⟨hx, e⟩
    simp [this]
  | succ n ih =>
    intro a b hab ha hb Z hZ hn
    have hne : Z.Nonempty := Finset.card_pos.1 (by omega)
    let z := Z.max' hne
    have hz := (hZ z).1 (Z.max'_mem hne)
    have az : a < z := lt_of_le_of_ne hz.1.1 fun e => ha (by rw [e]; exact hz.2)
    have zb : z < b := lt_of_le_of_ne hz.1.2 fun e => hb (by rw [← e]; exact hz.2)
    -- a point c before z with no zero in [c, z)
    obtain ⟨c, hac, hcz, hcn⟩ : ∃ c, a < c ∧ c < z ∧ ∀ x ∈ Ico c z, h x ≠ 0 := by
      by_cases q : (Z.erase z).Nonempty
      · let y := (Z.erase z).max' q
        have hy := (Z.erase z).max'_mem q
        have yz : y < z := lt_of_le_of_ne (Z.le_max' _ (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
        have ya : a ≤ y := ((hZ y).1 (Finset.mem_of_mem_erase hy)).1.1
        refine ⟨(y + z) / 2, by linarith, by linarith, fun x hx e => ?_⟩
        have : x ∈ Z.erase z := Finset.mem_erase.2 ⟨hx.2.ne, (hZ x).2 ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, e⟩⟩
        have := (Z.erase z).le_max' _ this
        have h1 := hx.1
        change x ≤ y at this
        linarith
      · refine ⟨(a + z) / 2, by linarith, by linarith, fun x hx e => q ⟨x, Finset.mem_erase.2 ⟨hx.2.ne, (hZ x).2 ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, e⟩⟩⟩⟩
    have hR : ∀ x ∈ Ioc z b, h x ≠ 0 := fun x hx e => by
      have := Z.le_max' _ ((hZ x).2 ⟨⟨by linarith [hx.1], hx.2⟩, e⟩)
      exact absurd hx.1 (not_lt.2 this)
    have sL : ∀ x ∈ Ico c z, (0 < h c ↔ 0 < h x) := fun x hx => sign_const hc hx.1 fun y hy => hcn y ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩
    have sR : ∀ x ∈ Ioc z b, (0 < h x ↔ 0 < h b) := fun x hx => sign_const hc hx.2 fun y hy => hR y ⟨lt_of_lt_of_le hx.1 hy.1, hy.2⟩
    have nb : Ioo c b ∈ 𝓝 z := Ioo_mem_nhds hcz zb
    have flip : ¬ (0 < h c ↔ 0 < h b) := by
      intro q
      by_cases p : 0 < h c
      · refine hm z hz.2 (mem_of_superset nb fun x hx => ?_)
        show h z ≤ h x
        rw [hz.2]
        rcases lt_trichotomy x z with l | l | l
        · exact ((sL x ⟨hx.1.le, l⟩).1 p).le
        · rw [l, hz.2]
        · exact ((sR x ⟨l, hx.2.le⟩).2 (q.1 p)).le
      · refine hM z hz.2 (mem_of_superset nb fun x hx => ?_)
        show h x ≤ h z
        rw [hz.2]
        rcases lt_trichotomy x z with l | l | l
        · exact not_lt.1 fun k => p ((sL x ⟨hx.1.le, l⟩).2 k)
        · rw [l, hz.2]
        · exact not_lt.1 fun k => p (q.2 ((sR x ⟨l, hx.2.le⟩).1 k))
    have := ih a c hac.le ha (hcn c ⟨le_rfl, hcz⟩) (Z.erase z) (fun x => by
      rw [Finset.mem_erase, hZ]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h2.1, ?_⟩, h3⟩
        by_contra q
        have := Z.le_max' _ ((hZ x).2 ⟨h2, h3⟩)
        exact hcn x ⟨(not_le.1 q).le, lt_of_le_of_ne this h1⟩ h3
      · rintro ⟨h1, h2⟩
        exact ⟨(lt_of_le_of_lt h1.2 hcz).ne, ⟨h1.1, by linarith [h1.2]⟩, h2⟩) (by rw [Finset.card_erase_of_mem (Z.max'_mem hne), hn]; rfl)
    rw [Nat.even_add_one, this]
    tauto

/-- ODD CROSSING. h continuous, below v at a and above v at b, finitely many points of [a,b] at the level v, v not the value of a local extremum: the number of points is odd -/
theorem cross_odd {h : ℝ → ℝ} (hc : Continuous h) {a b v : ℝ} (hab : a ≤ b) (ha : h a < v) (hb : v < h b) (hM : ∀ x, h x = v → ¬ IsLocalMax h x) (hm : ∀ x, h x = v → ¬ IsLocalMin h x)
    (hf : {x | x ∈ Icc a b ∧ h x = v}.Finite) : Odd {x | x ∈ Icc a b ∧ h x = v}.ncard := by
  have k := cross_aux (h := fun x => h x - v) (hc.sub continuous_const) (fun x e q => hM x (by linarith) (by simpa [IsLocalMax, IsMaxFilter] using q)) (fun x e q => hm x (by linarith) (by simpa [IsLocalMin, IsMinFilter] using q))
    _ a b hab (by show h a - v ≠ 0; linarith) (by show h b - v ≠ 0; linarith) hf.toFinset (fun x => by simp [sub_eq_zero]) rfl
  rw [Set.ncard_eq_toFinset_card _ hf, ← Nat.not_even_iff_odd, k]
  intro q
  have := q.2 (by linarith)
  linarith

/-! ## 3. Stars -/
/-- k intervals [0,1) with a common end point -/
def Star (k : ℕ) : Set (Fin k → ℝ) := {z | (∀ i, 0 ≤ z i ∧ z i < 1) ∧ ∀ i j, i ≠ j → z i * z j = 0}

theorem star_leg {k : ℕ} {z : Fin k → ℝ} (hz : z ∈ Star k) {i : Fin k} (hi : z i ≠ 0) : z = Pi.single i (z i) := by
  ext j
  by_cases q : j = i
  · subst q; simp
  · rw [Pi.single_eq_of_ne q]; exact (mul_eq_zero.1 (hz.2 i j (Ne.symm q))).resolve_left hi

theorem single_mem {k : ℕ} (i : Fin k) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : (Pi.single i s : Fin k → ℝ) ∈ Star k := by
  refine ⟨fun j => ?_, fun a b hab => ?_⟩
  · by_cases q : j = i
    · subst q; simp [h0, h1]
    · rw [Pi.single_eq_of_ne q]; norm_num
  · by_cases q : a = i
    · rw [Pi.single_eq_of_ne (show b ≠ i from fun e => hab (q.trans e.symm)), mul_zero]
    · rw [Pi.single_eq_of_ne q, zero_mul]

/-- no continuous injective map from the plane minus a point to the line -/
theorem plane_line (c : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f {c}ᶜ) (hi : InjOn f {c}ᶜ) : False := by
  have rk : 1 < Module.rank ℝ (ℝ × ℝ) := by rw [rank_prod']; simp; norm_num
  -- three points with increasing values
  have hinf : ({c}ᶜ : Set (ℝ × ℝ)).Infinite := (Set.finite_singleton c).infinite_compl
  have hinf' := hinf.image hi
  obtain ⟨T, hT, hc⟩ := hinf'.exists_subset_card_eq 3
  obtain ⟨x, y, z, hxy, hyz, rfl⟩ : ∃ x y z : ℝ, x < y ∧ y < z ∧ T = {x, y, z} := by
    let o := T.orderIsoOfFin hc
    refine ⟨o 0, o 1, o 2, ?_, ?_, ?_⟩
    · exact o.strictMono (by decide)
    · exact o.strictMono (by decide)
    · ext w
      constructor
      · intro hw
        obtain ⟨i, hi'⟩ := o.surjective ⟨w, hw⟩
        have e : w = (o i : ℝ) := by rw [hi']
        fin_cases i <;> simp [e]
      · intro hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact (o _).2
  obtain ⟨p, hp, rfl⟩ := hT (show x ∈ (({x, y, z} : Finset ℝ) : Set ℝ) by simp)
  obtain ⟨q, hq, rfl⟩ := hT (show y ∈ (({f p, y, z} : Finset ℝ) : Set ℝ) by simp)
  obtain ⟨r, hr, rfl⟩ := hT (show z ∈ (({f p, f q, z} : Finset ℝ) : Set ℝ) by simp)
  have conn : IsPreconnected ({c, q}ᶜ : Set (ℝ × ℝ)) := (Set.Countable.isPathConnected_compl_of_one_lt_rank rk (Set.toFinite {c, q}).countable).isConnected.isPreconnected
  have sub : ({c, q}ᶜ : Set (ℝ × ℝ)) ⊆ {c}ᶜ := fun w hw h => hw (Or.inl h)
  have im := (conn.image f (hf.mono sub)).ordConnected
  have pm : p ∈ ({c, q}ᶜ : Set (ℝ × ℝ)) := by rintro (h | h); exacts [hp h, hxy.ne (by rw [h])]
  have rm : r ∈ ({c, q}ᶜ : Set (ℝ × ℝ)) := by rintro (h | h); exacts [hr h, hyz.ne' (by rw [h])]
  obtain ⟨w, hw, e⟩ := im.out ⟨p, pm, rfl⟩ ⟨r, rm, rfl⟩ ⟨hxy.le, hyz.le⟩
  exact hw (Or.inr (hi (sub hw) hq e))

/-- NO PLANE IN A STAR -/
theorem star_thin {k : ℕ} (g : ℝ × ℝ → Star k) (hg : Continuous g) (hi : Function.Injective g) : False := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, x ≠ c → (g x).1 ≠ 0 := by
    by_cases q : ∃ c, (g c).1 = 0
    · obtain ⟨c, hc⟩ := q
      exact ⟨c, fun x hx h => hx (hi (Subtype.ext (h.trans hc.symm)))⟩
    · push Not at q; exact ⟨0, fun x _ => q x⟩
  let s : ℝ × ℝ → ℝ := fun x => ∑ i, (g x).1 i
  have cg : ∀ i, Continuous fun x => (g x).1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp hg)
  have cs : Continuous s := continuous_finsetSum _ fun i _ => cg i
  have leg : ∀ x, x ≠ c → ∃ i, 0 < (g x).1 i ∧ (g x).1 = Pi.single i ((g x).1 i) := fun x hx => by
    have : ∃ i, (g x).1 i ≠ 0 := by by_contra q; push Not at q; exact hc x hx (funext q)
    obtain ⟨i, h⟩ := this
    exact ⟨i, lt_of_le_of_ne ((g x).2.1 i).1 (Ne.symm h), star_leg (g x).2 h⟩
  have val : ∀ x i, (g x).1 = Pi.single i ((g x).1 i) → s x = (g x).1 i ∧ ∑ j : Fin k, (j : ℝ) * (g x).1 j = i * (g x).1 i := fun x i h => by
    constructor
    · show ∑ j, (g x).1 j = _; rw [h]; simp
    · rw [Finset.sum_eq_single i]
      · intro j _ hj; rw [h, Pi.single_eq_of_ne hj, mul_zero]
      · simp
  refine plane_line c (fun x => (∑ j : Fin k, (j : ℝ) * (g x).1 j) / s x + s x) ?_ ?_
  · refine ContinuousOn.add (ContinuousOn.div (continuous_finsetSum _ fun i _ => continuous_const.mul (cg i)).continuousOn cs.continuousOn fun x hx => ?_) cs.continuousOn
    obtain ⟨i, h1, h2⟩ := leg x hx
    rw [(val x i h2).1]; exact h1.ne'
  · intro x hx y hy e
    obtain ⟨i, h1, h2⟩ := leg x hx
    obtain ⟨j, h3, h4⟩ := leg y hy
    have l1 := ((g x).2.1 i).2
    have l2 := ((g y).2.1 j).2
    simp only [(val x i h2).1, (val x i h2).2, (val y j h4).1, (val y j h4).2, mul_div_assoc, div_self h1.ne', div_self h3.ne', mul_one] at e
    have hij : i = j := by
      have a : (i : ℝ) < j + 1 := by linarith
      have b : (j : ℝ) < i + 1 := by linarith
      norm_cast at a b
      exact Fin.ext (by omega)
    subst hij
    have : (g x).1 i = (g y).1 i := by linarith
    exact hi (Subtype.ext (by rw [h2, h4, this]))

end PT4.Spc

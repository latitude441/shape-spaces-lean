/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.KeptFace.ParityCoc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

a function on the pairs of adjacent flags of a polytope with values in Z/2 whose sum around each cycle of two places is 0 comes from a function on the flags.

x : V -> E is a finite family of vectors, the empty set is a face, n = rk V. A flag is a chain f 0 < f 1 < .. < f n = V of faces, f i of rank i; f i = V for i >= n. Two flags are adjacent at j if they differ at j only. A flag has exactly one neighbour at each place 1 <= j < n.
1. `flag_conn`: two flags that agree at all places >= k are joined by steps at places < k. Induction on k: the facets of the face at place k + 1 are connected (`conn`).
2. Let m j be a function on the flags without their place j. Let (A) m i not change by a step at j, |i - j| >= 2, and (B) for the flags with all places given but i + 1 and i + 2: the sum of m (i+1) over the faces D at i + 2 plus the sum of m (i+2) over the faces R at i + 1 is 0. `lift`: for each r and each flag g there is chi on the flags that agree with g at the places >= r with chi(f) + chi(f') = m j (f) for f, f' adjacent at j < r. Step from r to r + 1: let K be the place r + 1 of g. For each facet D of K take the function for the flags through D; together they give chi0, right at the places j < r. For f, f' adjacent at r put d(f) = chi0(f) + chi0(f') + m r (f). By (A) and 1 d(f) depends on the face R = f (r-1) only: call it c(R). For a face e of K of codimension three, the sum of c(R) over the R above e is, by the count of the pairs R in D, the sum of the m (r-1) over the D plus the sum of the m r over the R, so it is 0 by (B). By the cocycle lemma `coc` c(R) = chi1(D) + chi1(D') for the two facets D, D' above R. So chi0(f) + chi1(f r) is right at r too.

**Fidelity.** No polytope is named; for a polytope v use x = hom v, n = d + 1. The function m j is evaluated at `update f j ∅`, the flag without its place j.

4. A second proof for the parity.

Let m be the function of Lemma 6 on pairs of adjacent flags of the 4-polytope P, with sum 0 on each cycle of flags through two given faces.
(1) Fix a facet D and a 2-face R of D. The flags through R and D form the cycle of (R, D); its sum is 0, so chi exists on them, up to a constant.
(2) Fix D. For an edge e of D in R and R' and an end u of e let c(e) = chi_R(u,e) + chi_R'(u,e) + m of the pair (u,e,R,D), (u,e,R',D). The cycle of (e, D) has four flags and sum 0, so c(e) does not depend on u. The cycle of (u, D) has sum 0, so the sum of c over the edges of D at u is 0. These edges form the 2-face of the polar of D that belongs to u. Lemma 5 for the polar of D changes the constants of the chi_R so that c = 0. So chi exists on the flags in D.
(3) Now the facets. For a 2-face R in D and D' let c(R) be the same sum over the pair of flags that differ in D, D'. The cycles of (e, R) and (u, R) have four flags, and the flags (u,e) of the polygon R are connected; so c(R) depends on R only. The cycle of (u, e) has sum 0, so the sum of c over the 2-faces at e is 0. They form the 2-face of the polar of P that belongs to e. Lemma 5 for the polar of P gives chi.

=== STATEMENTS
* flag_conn : Words. x, faces, ranks and facets are those; the empty set is a face; n is the rank of the whole. A FLAG is a chain f(0), f(1), .., f(n) of faces, each a facet of the next one, f(n) the whole. Two flags are ADJACENT at the place j if they differ at j only. (A) `flag_conn`: two flags that agree at all places >= k are joined by a chain of flags, each adjacent to the next one at a place below k. (B) `lift`: for each place j let m_j be a function on the flags without their place j, with values in Z/2. Let m_i not change if the flag changes at a place j that is not i, i-1 or i+1. For given places other than i+1 and i+2 let the sum of m_(i+1) over the possible faces at the place i+2 plus the sum of m_(i+2) over the possible faces at the place i+1 be 0. Then for each r <= n and each flag g there is a function chi on the flags with chi(f) + chi(f') = m_j(f) for all f, f' adjacent at a place j < r that agree with g from the place r on.
* pos : There is no step at the place 0
-/

/-! # Kept face: parity flag

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Function

set_option linter.unusedSectionVars false

namespace PT4.Au

open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty)

open PT4.Mk (Cov inter_face eq_of_rk coatom two conn)

variable {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E} {n : ℕ}

/-- a complete flag, as a function on the ranks -/
def Fl (x : V → E) (n : ℕ) (f : ℕ → Set V) : Prop := (∀ i < n, Cov x (f i) (f (i + 1))) ∧ ∀ i, n ≤ i → f i = Set.univ

/-- adjacent flags: they differ at the place `j` only -/
def Adj (x : V → E) (n j : ℕ) (f f' : ℕ → Set V) : Prop := Fl x n f ∧ Fl x n f' ∧ (∀ k, k ≠ j → f' k = f k) ∧ f' j ≠ f j

theorem Fl.rk_eq (hn : rk x Set.univ = n) {f : ℕ → Set V} (h : Fl x n f) {i : ℕ} (hi : i ≤ n) : rk x (f i) = i := by
  have : ∀ k ≤ n, rk x (f (n - k)) + k = n := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, h.2 n le_rfl, add_zero, hn]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (h.1 (n - (k + 1)) (by omega)).2.2
      rw [show n - (k + 1) + 1 = n - k by omega] at h2
      omega
  have := this (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at this
  omega

theorem Fl.vf {f : ℕ → Set V} (h : Fl x n f) (i : ℕ) : Vf x (f i) := by
  by_cases q : i < n
  · exact (h.1 i q).1
  · rw [h.2 i (not_lt.1 q)]; exact vf_univ x

theorem rk_zero (h0 : Vf x ∅) {Z : Set V} (h : rk x Z = 0) : Z = ∅ := by
  by_contra q
  have := face_rk_lt h0 (lt_of_le_of_ne (Set.empty_subset Z) (Ne.symm q))
  omega

theorem Fl.zero (h0 : Vf x ∅) (hn : rk x Set.univ = n) {f : ℕ → Set V} (h : Fl x n f) : f 0 = ∅ := rk_zero h0 (h.rk_eq hn (Nat.zero_le _))

/-- there is no step at the place 0 -/
theorem Adj.pos (h0 : Vf x ∅) (hn : rk x Set.univ = n) {j : ℕ} {f f' : ℕ → Set V} (h : Adj x n j f f') : 0 < j ∧ j < n := by
  constructor
  · by_contra q
    have : j = 0 := by omega
    subst this
    exact h.2.2.2 (by rw [h.1.zero h0 hn, h.2.1.zero h0 hn])
  · by_contra q
    exact h.2.2.2 (by rw [h.1.2 j (by omega), h.2.1.2 j (by omega)])

/-- a chain below a face -/
theorem chain (h0 : Vf x ∅) : ∀ (k : ℕ) (Z : Set V), Vf x Z → rk x Z = k → ∃ g : ℕ → Set V, g k = Z ∧ ∀ i < k, Cov x (g i) (g (i + 1)) := by
  intro k
  induction k with
  | zero => intro Z _ _; exact ⟨fun _ => Z, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro Z hZ hr
    obtain ⟨H, -, hH⟩ := coatom hZ _ ∅ rfl h0 (lt_of_le_of_ne (Set.empty_subset _) fun q => by rw [← q, rk_empty] at hr; omega)
    obtain ⟨g, g1, g2⟩ := ih H hH.1 (by have := hH.2.2; omega)
    refine ⟨update g (k + 1) Z, update_self _ _ _, fun i hi => ?_⟩
    by_cases q : i = k
    · subst q; rw [update_self, update_of_ne (by omega), g1]; exact hH
    · rw [update_of_ne (by omega), update_of_ne (by omega)]; exact g2 i (by omega)

theorem thru (h0 : Vf x ∅) (hn : rk x Set.univ = n) {f : ℕ → Set V} (hf : Fl x n f) {k : ℕ} (hk : k < n) {Z : Set V} (hZ : Cov x Z (f (k + 1))) :
    ∃ f', Fl x n f' ∧ (∀ i, k + 1 ≤ i → f' i = f i) ∧ f' k = Z := by
  have hr := hf.rk_eq hn (show k + 1 ≤ n by omega)
  obtain ⟨g, g1, g2⟩ := chain h0 k Z hZ.1 (by have := hZ.2.2; omega)
  refine ⟨fun i => if i ≤ k then g i else f i, ⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ite_eq_right (by omega), by simp [g1]⟩
  · by_cases q : i < k
    · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ite_true]; exact g2 i q
    · by_cases q' : i = k
      · subst q'; simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false]; rw [g1]; exact hZ
      · simp only [show ¬ i ≤ k by omega, show ¬ (i + 1 ≤ k) by omega, ite_false]; exact hf.1 i hi
  · simp only [show ¬ i ≤ k by omega, ite_false]; exact hf.2 i hi

/-- change one place -/
theorem Fl.upd {f : ℕ → Set V} (hf : Fl x n f) {i : ℕ} (hi : i + 2 ≤ n) {Z : Set V} (h1 : Cov x (f i) Z) (h2 : Cov x Z (f (i + 2))) : Fl x n (update f (i + 1) Z) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · by_cases q : k = i
    · subst q; rw [update_self, update_of_ne (by omega)]; exact h1
    · by_cases q' : k = i + 1
      · subst q'; rw [update_self, update_of_ne (by omega)]; exact h2
      · rw [update_of_ne q', update_of_ne (by omega)]; exact hf.1 k hk
  · rw [update_of_ne (by omega)]; exact hf.2 k hk

/-- FLAGS ARE CONNECTED: two flags that agree from the place `k` on are joined by steps at places below `k` -/
theorem flag_conn (h0 : Vf x ∅) (hn : rk x Set.univ = n) (P : (ℕ → Set V) → Prop) : ∀ k ≤ n, (∀ j f f', j < k → Adj x n j f f' → P f → P f') →
    ∀ f f', Fl x n f → Fl x n f' → (∀ i, k ≤ i → f' i = f i) → P f → P f' := by
  intro k
  induction k with
  | zero => intro _ _ f f' _ _ h hP; rw [show f' = f from funext fun i => h i (Nat.zero_le _)]; exact hP
  | succ k ih =>
    intro hk cl f f' hf hf' h hP
    have ih' := ih (by omega) fun j a b hj => cl j a b (by omega)
    have cf := hf.1 k (by omega)
    have cf' := hf'.1 k (by omega)
    rw [h (k + 1) le_rfl] at cf'
    have all := conn h0 (hf.vf (k + 1)) (fun F => Cov x F (f (k + 1)) ∧ ∀ h, Fl x n h → (∀ i, k + 1 ≤ i → h i = f i) → h k = F → P h) (fun F q => q.1) (F0 := f k)
      ⟨cf, fun g hg a b => ih' f g hf hg (fun i hi => by
        by_cases q : i = k
        · subst q; exact b
        · exact a i (by omega)) hP⟩ (by
        rintro F H ⟨hF, sF⟩ hH hFH
        refine ⟨hH, fun g hg a b => ?_⟩
        have rK := hf.rk_eq hn hk
        have r1 := hFH.2.2
        have r2 := hF.2.2
        have r3 := hH.2.2
        obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
        obtain ⟨a1, A1, A2, A3⟩ := thru h0 hn hf (show q + 1 < n by omega) hF
        obtain ⟨a2, B1, B2, B3⟩ := thru h0 hn A1 (show q < n by omega) (Z := F ∩ H) (by rw [A3]; exact hFH)
        have B4 : a2 (q + 1) = F := by rw [B2 _ le_rfl, A3]
        have B5 : ∀ i, q + 2 ≤ i → a2 i = f i := fun i hi => by rw [B2 i (by omega), A2 i (by omega)]
        have ne : H ≠ F := fun t => by rw [t, Set.inter_self] at r1; omega
        have c1 : Cov x (F ∩ H) H := cov_iff hFH.1 Set.inter_subset_right (by omega)
        have U := B1.upd (i := q) (by omega) (Z := H) (by rw [B3]; exact c1) (by rw [B5 _ le_rfl]; exact hH)
        have hU : Adj x n (q + 1) a2 (update a2 (q + 1) H) := ⟨B1, U, fun k hk => update_of_ne hk _ _, by rw [update_self, B4]; exact ne⟩
        refine ih' _ g U hg (fun i hi => ?_) (cl (q + 1) _ _ (by omega) hU (sF a2 B1 B5 B4))
        by_cases t : i = q + 1
        · subst t; rw [update_self]; exact b
        · rw [update_of_ne t, B5 i (by omega)]; exact a i (by omega))
    exact (all (f' k) cf').2 f' hf' h rfl

end PT4.Au

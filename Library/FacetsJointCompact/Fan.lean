/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.Stack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The lemma `FanOf`: the facets of a stacked extension are a complete simplicial fan.
The rays of the fan: the c_j and the last four coordinates of the vertices of the extension; its cones: the vertex sets of the unmarked facets, the sets c_j + A for the 2-faces A of the body j, and all their subsets.
(1) Let o = (1, 0) in R^5. The sum of the (1, c_j) is card J times o, because the sum of the c_j is 0. A facet form M_F is >= 0 at each (1, c_j), and > 0 when F is not the marked facet j (`inner_pos`: c_j is an inner point of the body j, and M_F is not 0 on this body). With two bodies M_F(o) > 0 for each F.
(2) Onto: for z in R^4 the line (0, z) + t o meets the boundary of the cone in one point q (`shoot`). If q is in an unmarked facet, z is a sum of its rays. If q is in the marked facet j, z is in the cone of the body j; the line from z in the direction - c_j leaves this cone in a 2-face A, so z is a sum of c_j and the rays of A.
(3) One to one: two sums for z lift to points (0, z) + t o and (0, z) + t' o on the boundary, so t = t' (`shoot_uniq`) and the lifted points are equal. If one of them is in an unmarked facet F, both have their support in F: M_F > 0 at the c_j. The vertices of F are independent: by `ExtS` a relation is in one body j, and there on the zero set of a form that is >= 0 and not 0 on the body, so in a 2-face, which is a triangle (`fac_li`). If both are in marked facets, it is the same facet j; the coefficients of c_j are equal by `shoot_uniq` in the cone of the body, and the rest is in one triangle.

Notes on the statements. Compactness of S is not used; S can be empty. No cited theorem.

=== STATEMENTS
* fanOf, shoot, shoot_uniq, inner_pos : The lemma `FanOf`: the facets of a stacked extension are a complete simplicial fan. `fanOf : FanOf`.
* zero_fac : The zero set of a form that is >= 0 and not 0 on the cone is in one facet
* supp_zero : a sum with coefficients >= 0 on the zero set of a form
* psi : a form of R^5 on the hyperplane phi_j = 1
* some_pos : a facet that is not the marked facet j is positive somewhere on the body j
* org : The origin is an inner point
* tri_z : a relation on the vertices of one 2-face
* ind : The vertices of an unmarked facet are independent
-/

/-! # Facets joint compact: fan

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp

section

variable {n : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV n} {l : Φ → EV n}

theorem shoot [Nonempty Φ] {o : EV n} (ho : ∀ F, 0 < l F ⬝ᵥ o) (z : EV n) : ∃ t : ℝ, (∀ F, 0 ≤ l F ⬝ᵥ (z + t • o)) ∧ ∃ F, l F ⬝ᵥ (z + t • o) = 0 := by
  obtain ⟨F0, h⟩ := Finite.exists_max fun F => -(l F ⬝ᵥ z) / (l F ⬝ᵥ o)
  have e : ∀ F t, l F ⬝ᵥ (z + t • o) = l F ⬝ᵥ z + t * (l F ⬝ᵥ o) := fun F t => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨-(l F0 ⬝ᵥ z) / (l F0 ⬝ᵥ o), fun F => ?_, F0, ?_⟩
  · rw [e]; have := (div_le_iff₀ (ho F)).1 (h F); linarith
  · rw [e, div_mul_cancel₀ _ (ho F0).ne']; ring

theorem shoot_uniq {o : EV n} (ho : ∀ F, 0 < l F ⬝ᵥ o) {z : EV n} {t t' : ℝ} (h : ∀ F, 0 ≤ l F ⬝ᵥ (z + t • o)) (h0 : ∃ F, l F ⬝ᵥ (z + t • o) = 0) (h' : ∀ F, 0 ≤ l F ⬝ᵥ (z + t' • o)) (h0' : ∃ F, l F ⬝ᵥ (z + t' • o) = 0) : t = t' := by
  have e : ∀ F t, l F ⬝ᵥ (z + t • o) = l F ⬝ᵥ z + t * (l F ⬝ᵥ o) := fun F t => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have key : ∀ {t t' : ℝ}, (∀ F, 0 ≤ l F ⬝ᵥ (z + t • o)) → (∃ F, l F ⬝ᵥ (z + t' • o) = 0) → t' ≤ t := fun {t t'} h ⟨F, h0⟩ => by
    have a := h F; rw [e] at a h0
    by_contra q; push Not at q
    have := mul_lt_mul_of_pos_right q (ho F); linarith
  exact le_antisymm (key h' h0) (key h h0')

theorem pol_neF (n0 : 0 < n) (P : Pol x l) : Nonempty Φ := by
  by_contra q; rw [not_nonempty_iff] at q
  obtain ⟨p, hp⟩ := P.pos
  obtain ⟨b, b0, hb⟩ := P.comp (-p) fun F => q.elim F
  have h : p ⬝ᵥ (-p) = ∑ i, b i * (p ⬝ᵥ x i) := (congrArg (p ⬝ᵥ ·) hb).trans (by simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul])
  have h1 : 0 ≤ ∑ i, b i * (p ⬝ᵥ x i) := Finset.sum_nonneg fun i _ => mul_nonneg (b0 i) (hp i).le
  have h2 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [dotProduct_neg] at h
  have p0 : p = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have nV : IsEmpty V := ⟨fun i => by have := hp i; rw [p0, zero_dotProduct] at this; exact lt_irrefl _ this⟩
  obtain ⟨b, -, hb⟩ := P.comp (Pi.single ⟨0, n0⟩ 1) fun F => q.elim F
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hb
  simpa using congrFun hb ⟨0, n0⟩

theorem inner_pos (P : Pol x l) {s : EV n} (hs : ∀ A, 0 < l A ⬝ᵥ s) {ψ : EV n} (h : ∀ v, 0 ≤ ψ ⬝ᵥ x v) {v0 : V} (h0 : 0 < ψ ⬝ᵥ x v0) : 0 < ψ ⬝ᵥ s := by
  have ev : ∀ A, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ l A ⬝ᵥ (s - ε • x v0) := fun A => by
    have c : Continuous fun ε : ℝ => l A ⬝ᵥ s - ε * (l A ⬝ᵥ x v0) := by fun_prop
    have := (c.tendsto 0).eventually (lt_mem_nhds (show 0 < l A ⬝ᵥ s - 0 * (l A ⬝ᵥ x v0) by rw [zero_mul, sub_zero]; exact hs A))
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; exact hε.le
  obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 ev).and self_mem_nhdsWithin).exists
  have h2 : 0 < ε := h2
  obtain ⟨b, b0, hb⟩ := P.comp _ h1
  have : 0 ≤ ψ ⬝ᵥ (s - ε • x v0) := by
    rw [hb]; simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (b0 i) (h i)
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  have := mul_pos h2 h0; linarith

/-- the zero set of a form that is >= 0 and not 0 on the cone is in one facet -/
theorem zero_fac (P : Pol x l) [Nonempty Φ] {ψ : EV n} (h : ∀ v, 0 ≤ ψ ⬝ᵥ x v) {v0 : V} (h0 : 0 < ψ ⬝ᵥ x v0) : ∃ A, ∀ v, ψ ⬝ᵥ x v = 0 → l A ⬝ᵥ x v = 0 := by
  classical
  by_contra k; push Not at k
  let s : EV n := ∑ v, if ψ ⬝ᵥ x v = 0 then x v else 0
  have ds : ∀ d : EV n, d ⬝ᵥ s = ∑ v, if ψ ⬝ᵥ x v = 0 then d ⬝ᵥ x v else 0 := fun d => by
    simp only [s, dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have hs : ∀ A, 0 < l A ⬝ᵥ s := fun A => by
    obtain ⟨v, h1, h2⟩ := k A
    rw [ds]
    refine Finset.sum_pos' (fun v _ => by split_ifs; exacts [P.nn A v, le_rfl]) ⟨v, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left h1]; exact lt_of_le_of_ne (P.nn A v) h2.symm
  have := inner_pos P hs h h0
  rw [ds] at this
  exact this.ne' (Finset.sum_eq_zero fun v _ => by split_ifs with q; exacts [q, rfl])

/-- a sum with coefficients >= 0 on the zero set of a form -/
theorem supp_zero {ι : Type} [Fintype ι] {X : ι → EV n} {d : EV n} (nn : ∀ i, 0 ≤ d ⬝ᵥ X i) {a : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) (h : d ⬝ᵥ ∑ i, a i • X i = 0) {i : ι} (hi : a i ≠ 0) : d ⬝ᵥ X i = 0 := by
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (a0 i) (nn i)).1 h i (Finset.mem_univ i))).resolve_left hi

end

section

variable {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {W Ψ : Type} [Fintype W] [Fintype Ψ]

/-- the data at one point y -/
structure At (p : ∀ j, U j → EV 4) (m : ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → EV 4) (c : J → EV 4) (x : W → EV 5) (M : Ψ → EV 5) (T : Ψ → W → Prop) (e : ∀ j, U j → W) (f : J → Ψ) : Prop where
  J2 : 2 ≤ Fintype.card J
  P : Pol x M
  tab : ∀ F w, M F ⬝ᵥ x w = 0 ↔ T F w
  PB : ∀ j, Pol (p j) (m j)
  tb : ∀ j A v, m j A ⬝ᵥ p j v = 0 ↔ Z j A v
  tri : ∀ j A, {v | Z j A v}.ncard = 3
  one : ∀ j v, φ j ⬝ᵥ p j v = 1
  oc : ∀ j, φ j ⬝ᵥ c j = 1
  inn : ∀ j A, 0 < m j A ⬝ᵥ c j
  bal : ∑ j, c j = 0
  ex : ∀ j v, x (e j v) = up 1 (p j v)
  on : ∀ j w, T (f j) w ↔ ∃ v, w = e j v
  inj : ∀ j, Function.Injective (e j)
  dj : ∀ i j, i ≠ j → ∀ w, T (f i) w → ¬ T (f j) w
  sm : ∀ F, (∀ j, F ≠ f j) → (LinearIndependent ℝ fun w : {w // T F w} => x w.1) ∨ ∃ j, ∀ b : W → ℝ, (∀ w, b w ≠ 0 → T F w) → ∑ w, b w • x w = 0 → ∀ w, (∀ v, w ≠ e j v) → b w = 0

variable {p : ∀ j, U j → EV 4} {m : ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → EV 4} {c : J → EV 4} {x : W → EV 5} {M : Ψ → EV 5} {T : Ψ → W → Prop} {e : ∀ j, U j → W} {f : J → Ψ}

/-- the lifted rays -/
def Xl (c : J → EV 4) (x : W → EV 5) : J ⊕ W → EV 5 := Sum.elim (fun j => up 1 (c j)) x

namespace At

variable (D : At p m Z φ c x M T e f)

include D

theorem tri_li (j : J) (A : Φ j) : LinearIndependent ℝ fun v : {v // m j A ⬝ᵥ p j v = 0} => p j v.1 := by
  refine fac_li (D.PB j) A ?_
  rw [show Nat.card {v // m j A ⬝ᵥ p j v = 0} = 3 from ?_]
  rw [← D.tri j A]; exact Nat.card_congr (Equiv.subtypeEquivRight fun v => D.tb j A v)

theorem neP (j : J) : Nonempty (Φ j) := pol_neF (by norm_num) (D.PB j)

/-- a form of R^5 on the hyperplane phi_j = 1 -/
theorem psi (F : Ψ) (j : J) (z : EV 4) : (Fin.tail (M F) + M F 0 • φ j) ⬝ᵥ z = M F ⬝ᵥ up (φ j ⬝ᵥ z) z := by
  nth_rewrite 3 [← up_eta (M F)]
  rw [up_dot, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

theorem psi_v (F : Ψ) (j : J) (v : U j) : (Fin.tail (M F) + M F 0 • φ j) ⬝ᵥ p j v = M F ⬝ᵥ x (e j v) := by rw [D.psi, D.one, D.ex]

/-- a facet that is not the marked facet j is positive somewhere on the body j -/
theorem some_pos {F : Ψ} {j : J} (h : F ≠ f j) : ∃ v, 0 < M F ⬝ᵥ x (e j v) := by
  by_contra k; push Not at k
  obtain ⟨r, hr⟩ := D.P.kf (f j) (M F) fun w hw => by
    obtain ⟨v, rfl⟩ := (D.on j w).1 ((D.tab _ _).1 hw)
    exact le_antisymm (k v) (D.P.nn _ _)
  exact h (D.P.jf _ _ r hr)

theorem c_pos {F : Ψ} {j : J} (h : F ≠ f j) : 0 < M F ⬝ᵥ up 1 (c j) := by
  obtain ⟨v, hv⟩ := D.some_pos h
  have := inner_pos (D.PB j) (D.inn j) (ψ := Fin.tail (M F) + M F 0 • φ j) (fun v => by rw [D.psi_v]; exact D.P.nn _ _) (v0 := v) (by rw [D.psi_v]; exact hv)
  rwa [D.psi, D.oc] at this

theorem f_c (j : J) : M (f j) ⬝ᵥ up 1 (c j) = 0 := by
  -- the form of the marked facet j vanishes on the body j, so at c_j
  obtain ⟨b, b0, hb⟩ := (D.PB j).comp (c j) fun A => (D.inn j A).le
  have := D.psi (f j) j (c j)
  rw [D.oc] at this
  rw [← this, hb]; simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun v _ => by rw [D.psi_v, (D.tab _ _).2 ((D.on j _).2 ⟨v, rfl⟩), mul_zero]

theorem nnX (F : Ψ) (i : J ⊕ W) : 0 ≤ M F ⬝ᵥ Xl c x i := by
  rcases i with j | w
  · by_cases h : F = f j
    · subst h; exact (D.f_c j).ge
    · exact (D.c_pos h).le
  · exact D.P.nn _ _

theorem neU (j : J) : Nonempty (U j) := by
  by_contra k; rw [not_nonempty_iff] at k
  obtain ⟨b, -, hb⟩ := (D.PB j).comp (c j) fun A => (D.inn j A).le
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hb
  have := D.oc j; rw [hb, dotProduct_zero] at this; exact zero_ne_one this

theorem f_inj {i j : J} (h : f i = f j) : i = j := by
  by_contra n
  obtain ⟨v⟩ := D.neU i
  have := (D.on i _).2 ⟨v, rfl⟩
  exact D.dj i j n _ this (h ▸ this)

/-- the origin is an inner point -/
theorem org (F : Ψ) : 0 < M F ⬝ᵥ up 1 (0 : EV 4) := by
  have s : ∑ j, up 1 (c j) = (Fintype.card J : ℝ) • up 1 (0 : EV 4) := by
    have : ∀ s : Finset J, ∑ j ∈ s, up 1 (c j) = up (s.card : ℝ) (∑ j ∈ s, c j) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => funext a; refine Fin.cases ?_ (fun a => ?_) a <;> simp [Jl.up]
      | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Finset.card_insert_of_notMem h, ih, up_add]; push_cast; rw [add_comm (1 : ℝ)]
    rw [this, D.bal, up_smul, smul_zero, mul_one, Finset.card_univ]
  obtain ⟨j, hj⟩ : ∃ j, F ≠ f j := by
    by_contra k; push Not at k
    have := Fintype.card_le_one_iff.2 fun i j => D.f_inj ((k i).symm.trans (k j))
    have := D.J2; omega
  have h : 0 < M F ⬝ᵥ ∑ j, up 1 (c j) := by
    rw [dotProduct_sum]; exact Finset.sum_pos' (fun i _ => D.nnX F (.inl i)) ⟨j, Finset.mem_univ _, D.c_pos hj⟩
  rw [s, dotProduct_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (Nat.cast_nonneg _)

/-- a relation on the vertices of one 2-face -/
theorem tri_z (j : J) (A : Φ j) {b : U j → ℝ} (hb : ∀ v, b v ≠ 0 → m j A ⬝ᵥ p j v = 0) (s : ∑ v, b v • p j v = 0) : ∀ v, b v = 0 := by
    classical
    have : Fintype {v // m j A ⬝ᵥ p j v = 0} := Fintype.ofFinite _
    have k := Fintype.linearIndependent_iff.1 (D.tri_li j A) (fun v => b v.1) (by
      rw [← s]
      exact Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun v _ hv => by
        have : b v = 0 := by by_contra q; exact hv ⟨⟨v, hb v q⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
        rw [this, zero_smul]) fun _ _ => rfl)
    intro v
    by_contra q; exact q (k ⟨v, hb v q⟩)

/-- the vertices of an unmarked facet are independent -/
theorem ind {F : Ψ} (hF : ∀ j, F ≠ f j) {b : W → ℝ} (hb : ∀ w, b w ≠ 0 → T F w) (s : ∑ w, b w • x w = 0) : b = 0 := by
  classical
  rcases D.sm F hF with li | ⟨j, h⟩
  · have : Fintype {w // T F w} := Fintype.ofFinite _
    have k := Fintype.linearIndependent_iff.1 li (fun w => b w.1) (by
      rw [← s]
      exact Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => by
        have : b w = 0 := by by_contra q; exact hw ⟨⟨w, hb w q⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
        rw [this, zero_smul]) fun _ _ => rfl)
    funext w
    by_contra q; exact q (k ⟨w, hb w q⟩)
  · have h0 := h b hb s
    have r : ∑ v, b (e j v) • p j v = 0 := by
      have : ∑ v, b (e j v) • x (e j v) = 0 := by
        rw [← s]
        refine Finset.sum_of_injOn (e j) (D.inj j).injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => ?_) fun _ _ => rfl
        rw [h0 w fun v q => hw ⟨v, Finset.mem_coe.2 (Finset.mem_univ _), q.symm⟩, zero_smul]
      funext a
      have := congrFun this a.succ
      simpa [Finset.sum_apply, D.ex, Jl.up] using this
    obtain ⟨v0, hv0⟩ := D.some_pos (hF j)
    have := D.neP j
    obtain ⟨A, hA⟩ := zero_fac (D.PB j) (ψ := Fin.tail (M F) + M F 0 • φ j) (fun v => by rw [D.psi_v]; exact D.P.nn _ _) (v0 := v0) (by rw [D.psi_v]; exact hv0)
    have z : ∀ v, b (e j v) = 0 := D.tri_z j A (fun v hv => hA v (by rw [D.psi_v]; exact (D.tab _ _).2 (hb _ hv))) r
    funext w
    by_cases q : ∃ v, w = e j v
    · obtain ⟨v, rfl⟩ := q; exact z v
    · push Not at q; exact h0 w q

end At

/-- the cones of the fan -/
def Kf (T : Ψ → W → Prop) (Z : ∀ j, Φ j → U j → Prop) (e : ∀ j, U j → W) (f : J → Ψ) : Set (Set (J ⊕ W)) :=
  {s | (∃ F, (∀ j, F ≠ f j) ∧ s ⊆ Sum.inr '' {w | T F w}) ∨ ∃ (j : J) (A : Φ j), s ⊆ insert (.inl j) ((fun v => .inr (e j v)) '' {v | Z j A v})}

namespace At

variable (D : At p m Z φ c x M T e f)

include D

/-- the body cell -/
theorem cell_f {j : J} {A : Φ j} {i : J ⊕ W} (h : i ∈ insert (.inl j) ((fun v => (.inr (e j v) : J ⊕ W)) '' {v | Z j A v})) : M (f j) ⬝ᵥ Xl c x i = 0 := by
  rcases h with rfl | ⟨v, -, rfl⟩
  · exact D.f_c j
  · exact (D.tab _ _).2 ((D.on j _).2 ⟨v, rfl⟩)

theorem cell_zero {a : J ⊕ W → ℝ} (ha : {i | a i ≠ 0} ∈ Kf T Z e f) : ∃ F, M F ⬝ᵥ ∑ i, a i • Xl c x i = 0 := by
  have k : ∀ F, (∀ i, a i ≠ 0 → M F ⬝ᵥ Xl c x i = 0) → M F ⬝ᵥ ∑ i, a i • Xl c x i = 0 := fun F h => by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ => by by_cases q : a i = 0; exacts [by rw [q, zero_mul], by rw [h i q, mul_zero]]
  rcases ha with ⟨F, -, s⟩ | ⟨j, A, s⟩
  · exact ⟨F, k F fun i hi => by obtain ⟨w, hw, rfl⟩ := s hi; exact (D.tab _ _).2 hw⟩
  · exact ⟨f j, k _ fun i hi => D.cell_f (s hi)⟩

theorem lift_eq (a : J ⊕ W → ℝ) : ∑ i, a i • Xl c x i = up 0 (∑ i, a i • Fin.tail (Xl c x i)) + (∑ i, a i • Xl c x i) 0 • up 1 (0 : EV 4) := by
  rw [up_smul, up_add, zero_add, mul_one, smul_zero, add_zero]
  funext k; refine Fin.cases ?_ (fun k => ?_) k
  · rw [up_zero]
  · simp [Jl.up, Fin.tail, Finset.sum_apply]

/-- the lifted points are equal -/
theorem lift_uniq {a a' : J ⊕ W → ℝ} (a0 : ∀ i, 0 ≤ a i) (a0' : ∀ i, 0 ≤ a' i) (ha : {i | a i ≠ 0} ∈ Kf T Z e f) (ha' : {i | a' i ≠ 0} ∈ Kf T Z e f)
    (h : ∑ i, a i • Fin.tail (Xl c x i) = ∑ i, a' i • Fin.tail (Xl c x i)) : ∑ i, a i • Xl c x i = ∑ i, a' i • Xl c x i := by
  have nn : ∀ a : J ⊕ W → ℝ, (∀ i, 0 ≤ a i) → ∀ F, 0 ≤ M F ⬝ᵥ ∑ i, a i • Xl c x i := fun a a0 F => by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (a0 i) (D.nnX F i)
  have e1 := D.lift_eq a; have e2 := D.lift_eq a'
  rw [← h] at e2
  have t := shoot_uniq (l := M) D.org (fun F => by rw [← e1]; exact nn a a0 F) (by simp only [← e1]; exact D.cell_zero ha) (fun F => by rw [← e2]; exact nn a' a0' F) (by simp only [← e2]; exact D.cell_zero ha')
  rw [e1, e2, t]

/-- both in one unmarked facet -/
theorem uniq1 {a a' : J ⊕ W → ℝ} (a0 : ∀ i, 0 ≤ a i) (a0' : ∀ i, 0 ≤ a' i) (h : ∑ i, a i • Xl c x i = ∑ i, a' i • Xl c x i) {F : Ψ} (hF : ∀ j, F ≠ f j) (hs : {i | a i ≠ 0} ⊆ Sum.inr '' {w | T F w}) : a = a' := by
  have z : M F ⬝ᵥ ∑ i, a i • Xl c x i = 0 := by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases q : a i = 0
    · rw [q, zero_mul]
    · obtain ⟨w, hw, rfl⟩ := hs q; rw [show M F ⬝ᵥ Xl c x (.inr w) = 0 from (D.tab _ _).2 hw, mul_zero]
  have k : ∀ a : J ⊕ W → ℝ, (∀ i, 0 ≤ a i) → M F ⬝ᵥ ∑ i, a i • Xl c x i = 0 → (∀ j, a (.inl j) = 0) ∧ ∀ w, a (.inr w) ≠ 0 → T F w := fun a a0 z =>
    ⟨fun j => by by_contra q; exact (D.c_pos (hF j)).ne' (supp_zero (D.nnX F) a0 z q), fun w q => (D.tab _ _).1 (supp_zero (D.nnX F) a0 z q)⟩
  obtain ⟨k1, k2⟩ := k a a0 z
  obtain ⟨k1', k2'⟩ := k a' a0' (h ▸ z)
  have r := D.ind hF (b := fun w => a (.inr w) - a' (.inr w)) (fun w q => by
      by_cases q1 : a (.inr w) = 0
      · exact k2' w fun q2 => q (by rw [q1, q2, sub_zero])
      · exact k2 w q1) (by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
      simp only [k1, k1', zero_smul, Finset.sum_const_zero, zero_add] at h
      simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h)
  funext i; rcases i with j | w
  · rw [k1, k1']
  · exact sub_eq_zero.1 (congrFun r w)

/-- both in one marked facet -/
theorem uniq2 {a a' : J ⊕ W → ℝ} (a0 : ∀ i, 0 ≤ a i) (a0' : ∀ i, 0 ≤ a' i) (h : ∑ i, a i • Xl c x i = ∑ i, a' i • Xl c x i) {j : J} {A A' : Φ j} (hs : {i | a i ≠ 0} ⊆ insert (.inl j) ((fun v => .inr (e j v)) '' {v | Z j A v}))
    (hs' : {i | a' i ≠ 0} ⊆ insert (.inl j) ((fun v => .inr (e j v)) '' {v | Z j A' v})) : a = a' := by
  classical
  have out : ∀ (a : J ⊕ W → ℝ) (A : Φ j), {i | a i ≠ 0} ⊆ insert (.inl j) ((fun v => .inr (e j v)) '' {v | Z j A v}) →
      (∀ i, i ≠ .inl j → (∀ v, i ≠ .inr (e j v)) → a i = 0) ∧ (∀ v, a (.inr (e j v)) ≠ 0 → m j A ⬝ᵥ p j v = 0) ∧ ∑ i, a i • Fin.tail (Xl c x i) = ∑ v, a (.inr (e j v)) • p j v + a (.inl j) • c j := fun a A hs => by
    have o1 : ∀ i, i ≠ .inl j → (∀ v, i ≠ .inr (e j v)) → a i = 0 := fun i h1 h2 => by
      by_contra q; rcases hs q with r | ⟨v, -, r⟩; exacts [h1 r, h2 v r.symm]
    refine ⟨o1, fun v q => ?_, ?_⟩
    · rcases hs q with r | ⟨v', h1, r⟩
      · cases r
      · rw [← D.inj j (Sum.inr_injective r)]; exact (D.tb _ _ _).2 h1
    · rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun i _ n => by rw [o1 (.inl i) (fun q => n (Sum.inl_injective q)) (fun v q => by cases q), zero_smul]) (fun q => absurd (Finset.mem_univ _) q), add_comm]
      congr 1
      refine (Finset.sum_of_injOn (e j) (D.inj j).injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => ?_) fun v _ => ?_).symm
      · rw [o1 (.inr w) (fun q => by cases q) (fun v q => hw ⟨v, Finset.mem_coe.2 (Finset.mem_univ _), (Sum.inr_injective q).symm⟩), zero_smul]
      · show _ = _ • Fin.tail (x (e j v)); rw [D.ex, up_tail]
  obtain ⟨o1, o2, o3⟩ := out a A hs
  obtain ⟨o1', o2', o3'⟩ := out a' A' hs'
  have ht : ∑ i, a i • Fin.tail (Xl c x i) = ∑ i, a' i • Fin.tail (Xl c x i) := by
    have := congrArg Fin.tail h
    funext k; have := congrFun this k; simpa [Fin.tail, Finset.sum_apply] using this
  rw [o3, o3'] at ht
  set r := ∑ v, a (.inr (e j v)) • p j v with hr
  set r' := ∑ v, a' (.inr (e j v)) • p j v with hr'
  have nn : ∀ (b : U j → ℝ), (∀ v, 0 ≤ b v) → ∀ B, 0 ≤ m j B ⬝ᵥ ∑ v, b v • p j v := fun b b0 B => by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]; exact Finset.sum_nonneg fun v _ => mul_nonneg (b0 v) ((D.PB j).nn B v)
  have zz : ∀ (b : U j → ℝ) B, (∀ v, b v ≠ 0 → m j B ⬝ᵥ p j v = 0) → m j B ⬝ᵥ ∑ v, b v • p j v = 0 := fun b B h => by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun v _ => by by_cases q : b v = 0; exacts [by rw [q, zero_mul], by rw [h v q, mul_zero]]
  have e1 : (r + a (.inl j) • c j) + (-a (.inl j)) • c j = r := by module
  have e2 : (r + a (.inl j) • c j) + (-a' (.inl j)) • c j = r' := by rw [ht]; module
  have t := shoot_uniq (l := m j) (D.inn j) (z := r + a (.inl j) • c j) (t := -a (.inl j)) (t' := -a' (.inl j)) (fun B => by rw [e1]; exact nn _ (fun v => a0 _) B) ⟨A, by rw [e1]; exact zz _ A o2⟩ (fun B => by rw [e2]; exact nn _ (fun v => a0' _) B) ⟨A', by rw [e2]; exact zz _ A' o2'⟩
  have t : a (.inl j) = a' (.inl j) := neg_injective t
  have rr : r = r' := by rw [← e1, ← e2, t]
  have o4 : ∀ v, a' (.inr (e j v)) ≠ 0 → m j A ⬝ᵥ p j v = 0 := fun v q => supp_zero ((D.PB j).nn A) (a := fun v => a' (.inr (e j v))) (fun v => a0' _) (by rw [← hr', ← rr]; exact zz _ A o2) q
  have fin := D.tri_z j A (b := fun v => a (.inr (e j v)) - a' (.inr (e j v))) (fun v q => by
      by_cases q1 : a (.inr (e j v)) = 0
      · exact o4 v fun q2 => q (by rw [q1, q2, sub_zero])
      · exact o2 v q1) (by simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 rr)
  funext i
  by_cases q : i = .inl j
  · rw [q, t]
  · by_cases q' : ∃ v, i = .inr (e j v)
    · obtain ⟨v, rfl⟩ := q'; exact sub_eq_zero.1 (fin v)
    · push Not at q'; rw [o1 i q q', o1' i q q']

theorem inj_f : Function.Injective fun a : Ck (Kf T Z e f) => ∑ i, a.1 i • Fin.tail (Xl c x i) := by
  rintro ⟨a, a0, ha⟩ ⟨a', a0', ha'⟩ h
  refine Subtype.ext ?_
  have L := D.lift_uniq a0 a0' ha ha' h
  rcases id ha with ⟨F, hF, s⟩ | ⟨j, A, s⟩
  · exact D.uniq1 a0 a0' L hF s
  · rcases id ha' with ⟨F, hF, s'⟩ | ⟨j', A', s'⟩
    · exact (D.uniq1 a0' a0 L.symm hF s').symm
    · by_cases q : j' = j
      · subst q; exact D.uniq2 a0 a0' L s s'
      · have z : M (f j) ⬝ᵥ ∑ i, a i • Xl c x i = 0 := by
          simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
          exact Finset.sum_eq_zero fun i _ => by by_cases q : a i = 0; exacts [by rw [q, zero_mul], by rw [D.cell_f (s q), mul_zero]]
        have z' : ∀ i, a' i = 0 := fun i => by
          by_contra hi
          have k := supp_zero (D.nnX (f j)) a0' (L ▸ z) hi
          rcases s' hi with rfl | ⟨v, -, rfl⟩
          · exact (D.c_pos fun k => q (D.f_inj k).symm).ne' k
          · exact D.dj j j' (Ne.symm q) _ ((D.tab _ _).1 k) ((D.on j' _).2 ⟨v, rfl⟩)
        exact D.uniq2 (A' := A) a0 a0' L s fun i hi => absurd (z' i) hi

theorem surj_f : Function.Surjective fun a : Ck (Kf T Z e f) => ∑ i, a.1 i • Fin.tail (Xl c x i) := by
  classical
  intro z
  have : Nonempty Ψ := pol_neF (by norm_num) D.P
  obtain ⟨t, h1, F, h2⟩ := shoot (l := M) D.org (up 0 z)
  obtain ⟨b, b0, hb⟩ := D.P.comp _ h1
  have sup : ∀ w, b w ≠ 0 → T F w := fun w q => (D.tab _ _).1 (supp_zero (D.P.nn F) b0 (hb ▸ h2) q)
  have tl : z = ∑ w, b w • Fin.tail (x w) := by
    have := congrArg Fin.tail hb
    funext k; have := congrFun this k; simpa [Fin.tail, Jl.up, Finset.sum_apply] using this
  by_cases hF : ∀ j, F ≠ f j
  · refine ⟨⟨Sum.elim (fun _ => 0) b, fun i => by rcases i with j | w; exacts [le_rfl, b0 w], .inl ⟨F, hF, fun i hi => ?_⟩⟩, ?_⟩
    · rcases i with j | w
      · exact absurd rfl hi
      · exact ⟨w, sup w hi, rfl⟩
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add]; exact tl.symm
  · push Not at hF
    obtain ⟨j, rfl⟩ := hF
    have zz : ∀ B, 0 ≤ m j B ⬝ᵥ z := fun B => by
      rw [tl]; simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      refine Finset.sum_nonneg fun w _ => ?_
      by_cases q : b w = 0
      · rw [q, zero_mul]
      · obtain ⟨v, rfl⟩ := (D.on j w).1 (sup w q); rw [D.ex, up_tail]; exact mul_nonneg (b0 _) ((D.PB j).nn B v)
    have := D.neP j
    obtain ⟨s, g1, A, g2⟩ := shoot (l := m j) (D.inn j) z
    have s0 : 0 ≤ -s := by
      by_contra q; push Not at q
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at g2
      have := mul_pos (show 0 < s by linarith) (D.inn j A); have := zz A; linarith
    obtain ⟨d, d0, hd⟩ := (D.PB j).comp _ g1
    have supd : ∀ v, d v ≠ 0 → Z j A v := fun v q => (D.tb _ _ _).1 (supp_zero ((D.PB j).nn A) d0 (hd ▸ g2) q)
    let a : J ⊕ W → ℝ := Sum.elim (fun i => if i = j then -s else 0) fun w => ∑ v, if w = e j v then d v else 0
    have av : ∀ v, a (.inr (e j v)) = d v := fun v => by
      show ∑ v', (if e j v = e j v' then d v' else 0) = d v
      rw [Finset.sum_eq_single v (fun v' _ n => ite_eq_right fun q => n (D.inj j q).symm) fun q => absurd (Finset.mem_univ _) q, ite_eq_left rfl]
    have ao : ∀ w, (∀ v, w ≠ e j v) → a (.inr w) = 0 := fun w h => Finset.sum_eq_zero fun v _ => ite_eq_right (h v)
    refine ⟨⟨a, fun i => ?_, .inr ⟨j, A, fun i hi => ?_⟩⟩, ?_⟩
    · rcases i with i | w
      · show 0 ≤ if i = j then -s else 0
        split_ifs; exacts [s0, le_rfl]
      · exact Finset.sum_nonneg fun v _ => by split_ifs; exacts [d0 v, le_rfl]
    · rcases i with i | w
      · left; by_contra q; exact hi (ite_eq_right fun k => q (by rw [k]))
      · by_cases q : ∃ v, w = e j v
        · obtain ⟨v, rfl⟩ := q; exact .inr ⟨v, supd v (by rw [← av v]; exact hi), rfl⟩
        · push Not at q; exact absurd (ao w q) hi
    · show ∑ i, a i • Fin.tail (Xl c x i) = z
      rw [Fintype.sum_sum_type]
      have s1 : ∑ i, a (.inl i) • Fin.tail (Xl c x (.inl i)) = (-s) • c j := by
        rw [Finset.sum_eq_single j (fun i _ n => by rw [show a (.inl i) = 0 from ite_eq_right n, zero_smul]) fun q => absurd (Finset.mem_univ _) q]
        rw [show a (.inl j) = -s from ite_eq_left rfl]; show _ • Fin.tail (up 1 (c j)) = _; rw [up_tail]
      have s2 : ∑ w, a (.inr w) • Fin.tail (Xl c x (.inr w)) = ∑ v, d v • p j v := by
        refine (Finset.sum_of_injOn (e j) (D.inj j).injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun w _ hw => ?_) fun v _ => ?_).symm
        · rw [ao w fun v q => hw ⟨v, Finset.mem_coe.2 (Finset.mem_univ _), q.symm⟩, zero_smul]
        · rw [av]; show _ = _ • Fin.tail (x (e j v)); rw [D.ex, up_tail]
      rw [s1, s2, ← hd]; module

end At

end

/-- **FAN OF A STACKED EXTENSION** -/
theorem fanOf : FanOf := by
  intro S _ _ _ J _ U Φ _ _ p m Z φ a c J2 C ⟨W, Ψ, _, _, x, M, T, e, f, P, q1, q2, q3, q4, q5, q6⟩
  have D : ∀ y, At (p y) (m y) Z (fun j => φ j y) (fun j => c j y) (x y) (M y) T e f := fun y =>
    { J2 := J2, P := P.pol y, tab := P.tab y, PB := fun j => (C.fam j).pol y, tb := fun j => (C.fam j).tab y, tri := C.tri, one := C.one y, oc := C.oc y, inn := C.inn y, bal := C.bal y, ex := q1 y, on := q3, inj := q4, dj := q5
      sm := fun F hF => by
        rcases q6 F hF with h | ⟨j, -, h⟩
        · exact .inl (h y)
        · exact .inr ⟨j, h y⟩ }
  refine ⟨J ⊕ W, inferInstance, Kf T Z e f, fun y i => Fin.tail (Xl (fun j => c j y) (x y) i), .inl, fun j v => .inr (e j v), ?_, fun i => ?_, fun y => ⟨(D y).inj_f, (D y).surj_f⟩, fun y j => ?_, fun y j v => ?_, fun j A => .inr ⟨j, A, ?_⟩⟩
  · rintro s (⟨F, hF, h⟩ | ⟨j, A, h⟩) s' hs
    exacts [.inl ⟨F, hF, hs.trans h⟩, .inr ⟨j, A, hs.trans h⟩]
  · rcases i with j | w
    · intro k; have := C.cc j k; simpa [Xl, Jl.up, Fin.tail] using this
    · intro k; exact P.xr w k.succ
  · show Fin.tail (up 1 (c j y)) = _; rw [up_tail]
  · show Fin.tail (x y (e j v)) = _; rw [q1, up_tail]
  · exact Set.Subset.rfl

end PT4.Jq

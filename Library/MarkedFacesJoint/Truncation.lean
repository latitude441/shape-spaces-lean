/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesJoint.Paths

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
X_y a polytope with vertices M + W, M marked. The new vertices belong to (q, v, R): R a 2-face (a closed set in exactly two facets), {q, v} an edge in R, q unmarked.

The truncation of every polytope with marked vertices.
New points. (1) If z is an extreme ray and s its closed set, then four independent vertices in s leave two dimensions free; so s is a vertex, an edge or a 2-face. In a 2-face three vertices span it, so Cramer's rule with one third vertex b of R serves. (2) A facet F with marked vertices only is not cut; its vertices stay, so its form is known from them.
(3) For (P3) let a be on such a facet F, and let z be 0 at all facet forms at a with a new vertex. Let {q, a} be an edge, q unmarked. N_e(z) = a_e(z) - (c^2/64) a_a(z) = 0; a_e contains only facets with q, so a_e(z) = 0; a_a contains l_F and forms of facets with an unmarked vertex, so l_F(z) = 0. So all facet forms of X_y at a are 0 at z.

Notes on the statements. (G1), (G2) are not in the text; No cited theorem, no small functions; S need not be closed.

=== STATEMENTS
* trF_pol, trF_top : The truncation of every polytope with marked vertices. X_y a polytope with vertices M + W, M marked. The new vertices belong to (q, v, R): R a 2-face (a closed set in exactly two facets), {q, v} an edge in R, q unmarked.
* pol_mix : As `pol_simple`; a facet without a simple vertex is given with its facts
* uF_pos : The new vertex is a positive combination of the three corners, and N_q = N_e = 0 there
* trF_ext : AN EXTREME RAY of the truncated cone is a marked sum or a new vertex
* trF_four : Each new vertex is on exactly four facets
* connF_face : The vertices of a facet without marked vertices are connected
* ZF_clo : a face with marked vertices only stays a face
-/

/-! # Marked faces joint: truncation

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp PT4.Fa

section

variable {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {N : Φ → EV 5}

/-- as `pol_simple`; a facet without a simple vertex is given with its facts -/
theorem pol_mix (nn : ∀ f i, 0 ≤ N f ⬝ᵥ x i) (pos : ∃ p : EV 5, ∀ i, 0 < p ⬝ᵥ x i) (comp : ∀ y, (∀ f, 0 ≤ N f ⬝ᵥ y) → ∃ c : V → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • x i)
    (kv : ∀ i y, (∀ f, N f ⬝ᵥ x i = 0 → N f ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x i) (iv : ∀ i j, ∀ c : ℝ, x j = c • x i → j = i) (cov : ∀ f, (∃ i, N f ⬝ᵥ x i = 0 ∧ Nat.card {f // N f ⬝ᵥ x i = 0} = 4) ∨ ((∃ i, 0 < N f ⬝ᵥ x i) ∧ (∀ y, (∀ i, N f ⬝ᵥ x i = 0 → y ⬝ᵥ x i = 0) → ∃ c : ℝ, y = c • N f) ∧ ∀ f', ∀ c : ℝ, N f' = c • N f → f' = f)) : Pol x N := by
  classical
  refine ⟨nn, pos, fun f => ?_, kv, fun f y hy => ?_, iv, fun f f' c hc => ?_, comp⟩
  · rcases cov f with ⟨i, h1, h2⟩ | h
    swap
    · exact h.1
    obtain ⟨w, hw⟩ := dirs4 h2 (kv i) fun _ => 1
    obtain ⟨ε, c, e0, c0, e⟩ := step_v nn comp i fun f hf => by rw [hw f hf]; exact zero_le_one
    by_contra k; push Not at k
    have e1 := congrArg (N f ⬝ᵥ ·) e
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, h1, hw f h1, smul_eq_mul, zero_add, mul_one] at e1
    have : ∑ v, c v * (N f ⬝ᵥ x v) ≤ 0 := Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (c0 v) (k v)
    linarith
  · rcases cov f with ⟨i, h1, h2⟩ | h
    swap
    · exact h.2.1 y hy
    choose w hw using fun k : Φ => dirs4 h2 (kv i) fun f => if f = k then 1 else 0
    have yw : ∀ k, N k ⬝ᵥ x i = 0 → k ≠ f → y ⬝ᵥ w k = 0 := fun k hk kf => by
      obtain ⟨ε, c, e0, c0, e⟩ := step_v nn comp i (w := w k) fun f hf => by rw [hw k f hf]; split_ifs <;> norm_num
      have z0 : N f ⬝ᵥ ∑ v, c v • x v = 0 := by rw [← e, dotProduct_add, dotProduct_smul, h1, hw k f h1, ite_eq_right kf.symm]; simp
      have z1 : y ⬝ᵥ ∑ v, c v • x v = 0 := by
        rw [dotProduct_sum]; refine Finset.sum_eq_zero fun v _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        by_cases q : c v = 0
        · rw [q, zero_mul]
        · rw [hy v (sum_zero' nn c0 z0 q), mul_zero]
      rw [← e, dotProduct_add, dotProduct_smul, hy i h1, zero_add, smul_eq_mul] at z1
      exact (mul_eq_zero.1 z1).resolve_left e0.ne'
    refine ⟨y ⬝ᵥ w f, funext fun a => ?_⟩
    obtain ⟨c, hc⟩ := expand (kv i) hw (Pi.single a 1)
    have e := congrArg (y ⬝ᵥ ·) hc
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, hy i h1, smul_eq_mul, mul_zero, add_zero] at e
    rw [Finset.sum_eq_single f (fun k _ hk => by
      by_cases q : N k ⬝ᵥ x i = 0
      · rw [yw k q hk, mul_zero]
      · rw [ite_eq_right q, zero_mul]) (fun q => absurd (Finset.mem_univ f) q), ite_eq_left h1, dotProduct_single, dotProduct_single, mul_one, mul_one] at e
    rw [e, Pi.smul_apply, smul_eq_mul, mul_comm]
  · by_contra ne
    rcases cov f with ⟨i, h1, h2⟩ | h
    swap
    · exact ne (h.2.2 f' c hc)
    obtain ⟨w, hw⟩ := dirs4 h2 (kv i) fun k => if k = f' then 1 else 0
    have h3 : N f' ⬝ᵥ x i = 0 := by rw [hc, smul_dotProduct, h1, smul_zero]
    have e1 := hw f' h3
    rw [ite_eq_left rfl, hc, smul_dotProduct, hw f h1, ite_eq_right (Ne.symm ne), smul_zero] at e1
    exact zero_ne_one e1

theorem facet_more (P : Pol x N) (F : Φ) (a b : V) : ∃ v, N F ⬝ᵥ x v = 0 ∧ v ≠ a ∧ v ≠ b := by
  by_contra k; push Not at k
  have := facet_rk P F (A := Submodule.span ℝ (Set.range ![x a, x b])) fun v hv => by
    by_cases q : v = a
    · exact Submodule.subset_span ⟨0, by rw [q]; rfl⟩
    · exact Submodule.subset_span ⟨1, by rw [k v hv q]; rfl⟩
  have h := finrank_range_le_card (R := ℝ) ![x a, x b]
  rw [Fintype.card_fin] at h
  have h : finrank ℝ (Submodule.span ℝ (Set.range ![x a, x b])) ≤ 2 := h
  omega

end

variable {M W Φ : Type}

/-- the 2-faces with an unmarked corner q and an edge {q, v} -/
structure G2 (Z : Φ → M ⊕ W → Prop) : Type where
  q : W
  v : M ⊕ W
  R : Set (M ⊕ W)
  vq : v ≠ .inr q
  hq : .inr q ∈ R
  hv : v ∈ R
  c2 : Clo Z {.inr q, v}
  c3 : Clo Z R
  tw : Set.ncard {F | ∀ w ∈ R, Z F w} = 2

def G2.e {Z : Φ → M ⊕ W → Prop} (g : G2 Z) : EE Z := ⟨{.inr g.q, g.v}, g.q, g.v, g.vq, rfl, g.c2⟩

/-- the name of a third vertex -/
noncomputable def G2.b {Z : Φ → M ⊕ W → Prop} (g : G2 Z) : M ⊕ W := by classical exact if h : ∃ b ∈ g.R, b ≠ .inr g.q ∧ b ≠ g.v then h.choose else g.v

theorem G2.ext' {Z : Φ → M ⊕ W → Prop} {g g' : G2 Z} (h1 : g.q = g'.q) (h2 : g.v = g'.v) (h3 : g.R = g'.R) : g = g' := by
  cases g; cases g'; cases h1; cases h2; cases h3; rfl

section

variable [Fintype M] [Fintype W] [Fintype Φ] {x : M ⊕ W → EV 5} {l : Φ → EV 5} {Z : Φ → M ⊕ W → Prop}

instance : Finite (G2 Z) := Finite.of_injective (fun g : G2 Z => (g.q, g.v, g.R)) fun g g' h => by
  simp only [Prod.mk.injEq] at h; exact G2.ext' h.1 h.2.1 h.2.2

noncomputable instance : Fintype (G2 Z) := Fintype.ofFinite _

theorem tab_eq' (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {B : Set (M ⊕ W)} : Clo Z B = Cl0 x l B := by rw [tab_eq tab]

theorem G2.tw' (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (g : G2 Z) : Set.ncard {F | ∀ w ∈ g.R, l F ⬝ᵥ x w = 0} = 2 := by simp only [tab]; exact g.tw

theorem G2.b_spec (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (g : G2 Z) : g.b ∈ g.R ∧ g.b ≠ .inr g.q ∧ g.b ≠ g.v := by
  have h : ∃ b ∈ g.R, b ≠ .inr g.q ∧ b ≠ g.v := two_ex P (by have := g.c3; rwa [tab_eq' tab] at this) (g.tw' tab) _ _
  have : g.b = h.choose := by unfold G2.b; rw [dif_pos h]
  rw [this]; exact h.choose_spec

theorem G2.all (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (g : G2 Z) {F : Φ} (h1 : Z F (.inr g.q)) (h2 : Z F g.v) (h3 : Z F g.b) : ∀ w ∈ g.R, Z F w := fun w hw => by
  obtain ⟨b1, b2, b3⟩ := g.b_spec P tab
  have m : x w ∈ Submodule.span ℝ (Set.range ![x (.inr g.q), x g.v, x g.b]) := by
    rw [two_span P (by have := g.c3; rwa [tab_eq' tab] at this) (g.tw' tab) g.vq.symm b2.symm b3.symm g.hq g.hv b1]; exact Submodule.subset_span ⟨w, hw, rfl⟩
  exact (tab _ _).1 (spn0 (fun i => by fin_cases i; exacts [(tab _ _).2 h1, (tab _ _).2 h2, (tab _ _).2 h3]) m)

/-- the facet F contains R -/
def ZF0 (Z : Φ → M ⊕ W → Prop) (F : Φ) (R : Set (M ⊕ W)) : Prop := ∀ w ∈ R, Z F w

theorem mkT (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {T : Set (M ⊕ W)} (hT : Cl0 x l T) {q : W} {v w0 : M ⊕ W} (vq : v ≠ .inr q) (c2 : Clo Z {.inr q, v}) (hq : .inr q ∈ T) (hv : v ∈ T) (h1 : w0 ∈ T) (h2 : w0 ≠ .inr q) (h3 : w0 ≠ v) : ∃ g : G2 Z, g.q = q ∧ g.v = v ∧ g.R ⊆ T := by
  obtain ⟨R, c1, qR, vR, RT, b, bR, bq, bv, sp⟩ := two_up P hT vq (by rwa [tab_eq' tab] at c2) hq hv h1 h2 h3
  have tw := ridgeR P vq.symm bq.symm bv.symm qR vR bR c1 sp
  simp only [tab] at tw
  exact ⟨⟨q, v, R, vq, qR, vR, c2, by rw [tab_eq' tab]; exact c1, tw⟩, rfl, rfl, RT⟩

theorem mkF2 (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {F : Φ} {q : W} (hq : Z F (.inr q)) : ∃ g : G2 Z, g.q = q ∧ ZF0 Z F g.R := by
  obtain ⟨w1, a1, a2, -⟩ := facet_more P F (.inr q) (.inr q)
  obtain ⟨v, v1, v2, v3⟩ := edge_up P (clo_facet F) (q := .inr q) ((tab _ _).2 hq) a1 a2
  obtain ⟨w0, b1, b2, b3⟩ := facet_more P F (.inr q) v
  obtain ⟨g, g1, -, g2⟩ := mkT P tab (clo_facet F) v2 (by rw [tab_eq' tab]; exact v3) ((tab _ _).2 hq) v1 b1 b2 b3
  exact ⟨g, g1, fun w hw => (tab _ _).1 (g2 hw)⟩

theorem mkE2 (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (e : EE Z) {q : W} (hq : .inr q ∈ e.1) : ∃ g : G2 Z, g.q = q ∧ g.e = e := by
  obtain ⟨v, vq, he⟩ := e.at hq
  obtain ⟨F, -⟩ := on_facet P v
  obtain ⟨w0, -, b2, b3⟩ := facet_more P F (.inr q) v
  obtain ⟨g, g1, g2, -⟩ := mkT P tab clo_univ vq (by rw [← he]; obtain ⟨_, _, _, _, h⟩ := e.2; exact h) trivial trivial (trivial : w0 ∈ Set.univ) b2 b3
  exact ⟨g, g1, Subtype.ext (by rw [he, ← g1, ← g2]; rfl)⟩

/-- the new vertices -/
noncomputable def uF (x : M ⊕ W → EV 5) (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) (g : G2 Z) : EV 5 :=
  ((NN l Z c (.inl g.q) ⬝ᵥ x g.v) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.b) - (NN l Z c (.inl g.q) ⬝ᵥ x g.b) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.v)) • x (.inr g.q) +
  ((NN l Z c (.inl g.q) ⬝ᵥ x g.b) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x (.inr g.q)) - (NN l Z c (.inl g.q) ⬝ᵥ x (.inr g.q)) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.b)) • x g.v +
  ((NN l Z c (.inl g.q) ⬝ᵥ x (.inr g.q)) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.v) - (NN l Z c (.inl g.q) ⬝ᵥ x g.v) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x (.inr g.q))) • x g.b

/-- the table of the truncated polytope -/
def ZF (Z : Φ → M ⊕ W → Prop) : W ⊕ (EE Z ⊕ Φ) → M ⊕ G2 Z → Prop
  | .inl _, .inl _ => False
  | .inl q, .inr g => g.q = q
  | .inr (.inl e), .inl m => .inl m ∈ e.1
  | .inr (.inl e), .inr g => e = g.e
  | .inr (.inr F), .inl m => Z F (.inl m)
  | .inr (.inr F), .inr g => ∀ w ∈ g.R, Z F w

/-- the vertices of the truncated polytope -/
noncomputable def xF (x : M ⊕ W → EV 5) (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) : M ⊕ G2 Z → EV 5 := Sum.elim (fun m => x (.inl m)) (uF x l Z c)

set_option maxHeartbeats 800000 in
/-- the new vertex is a positive combination of the three corners, and N_q = N_e = 0 there -/
theorem uF_pos (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (g : G2 Z) : ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ uF x l Z c g = r • x (.inr g.q) + s • x g.v + t • x g.b ∧ NN l Z c (.inl g.q) ⬝ᵥ uF x l Z c g = 0 ∧ NN l Z c (.inr (.inl g.e)) ⬝ᵥ uF x l Z c g = 0 ∧ r = (NN l Z c (.inl g.q) ⬝ᵥ x g.v) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.b) - (NN l Z c (.inl g.q) ⬝ᵥ x g.b) * (NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.v) := by
  have pp := p_pos P tab
  obtain ⟨-, gbq, gbv⟩ := g.b_spec P tab
  have cc := D.c0
  have cc1 := D.c1
  have c1 : Clo Z {.inr g.q} := clo_one' P tab _
  have c2 := clo_mk P tab g.e
  have vq : ∀ w, NN l Z c (.inl g.q) ⬝ᵥ x w = al l Z {.inr g.q} ⬝ᵥ x w - c / 8 * (al l Z ∅ ⬝ᵥ x w) := fun w => by simp only [NN, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have ve : ∀ w, NN l Z c (.inr (.inl g.e)) ⬝ᵥ x w = al l Z g.e.1 ⬝ᵥ x w - c ^ 2 / 64 * (al l Z (mk0 g.e.1) ⬝ᵥ x w) := fun w => by simp only [NN, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have be : g.b ∉ g.e.1 := by rintro (h | h); exacts [gbq h, gbv h]
  have qm : (.inr g.q : M ⊕ W) ∉ mk0 g.e.1 := by rintro ⟨-, m, h⟩; cases h
  have e1 := vq (.inr g.q); have e2 := vq g.v; have e3 := vq g.b; have e4 := ve (.inr g.q); have e5 := ve g.v; have e6 := ve g.b
  rw [al_mem' tab (show (.inr g.q : M ⊕ W) ∈ ({.inr g.q} : Set (M ⊕ W)) from rfl)] at e1
  rw [al_mem' tab (show (.inr g.q : M ⊕ W) ∈ g.e.1 from .inl rfl)] at e4
  rw [al_mem' tab (show g.v ∈ g.e.1 from .inr rfl)] at e5
  have a1 := D.cl _ c1 g.v g.vq; have a2 := D.cl _ c1 g.b gbq; have a3 : c * (al l Z ∅ ⬝ᵥ x g.b) ≤ al l Z g.e.1 ⬝ᵥ x g.b := D.cl _ g.c2 g.b be; have a4 := D.cl _ c2 _ qm
  have b1 := al_le P (Z := Z) {.inr g.q} g.b; have b2 := al_le P (Z := Z) (mk0 g.e.1) (.inr g.q); have b3 := al_le P (Z := Z) (mk0 g.e.1) g.b
  have b4 : 0 ≤ al l Z (mk0 g.e.1) ⬝ᵥ x g.v := al_nn' P tab _ _
  have pq := pp (.inr g.q); have pv := pp g.v; have pb := pp g.b
  have key : ∀ {pq' pv' pb' A1 B1 C1 A2 B2 C2 aqv aqb aeb mq mv mb : ℝ}, 0 < pq' → 0 < pv' → 0 < pb' → A1 = 0 - c / 8 * pq' → B1 = aqv - c / 8 * pv' → C1 = aqb - c / 8 * pb' → A2 = 0 - c ^ 2 / 64 * mq → B2 = 0 - c ^ 2 / 64 * mv → C2 = aeb - c ^ 2 / 64 * mb →
      c * pv' ≤ aqv → c * pb' ≤ aqb → c * pb' ≤ aeb → c * pq' ≤ mq → aqb ≤ pb' → mq ≤ pq' → mb ≤ pb' → 0 ≤ mv → 0 < B1 * C2 - C1 * B2 ∧ 0 < C1 * A2 - A1 * C2 ∧ 0 < A1 * B2 - B1 * A2 := by
    intro pq' pv' pb' A1 B1 C1 A2 B2 C2 aqv aqb aeb mq mv mb pq pv pb e1 e2 e3 e4 e5 e6 a1 a2 a3 a4 b1 b2 b3 b4
    have cp : ∀ {t : ℝ}, 0 < t → 0 < c * t := fun h => mul_pos cc h
    have cle : ∀ {t : ℝ}, 0 < t → c ^ 2 * t ≤ c * t := fun h => by nlinarith [mul_pos cc h]
    have c2p : 0 ≤ c ^ 2 / 64 := by positivity
    have hB1 : 7 / 8 * (c * pv') ≤ B1 := by linarith
    have hC1 : 7 / 8 * (c * pb') ≤ C1 := by linarith
    have hC1' : C1 ≤ pb' := by have := cp pb; linarith
    have hA2 : A2 ≤ -(c ^ 2 / 64 * (c * pq')) := by have := mul_le_mul_of_nonneg_left a4 c2p; linarith
    have hA2' : -(c ^ 2 / 64 * pq') ≤ A2 := by have := mul_le_mul_of_nonneg_left b2 c2p; linarith
    have hB2 : B2 ≤ 0 := by have := mul_nonneg c2p b4; linarith
    have hC2 : 63 / 64 * (c * pb') ≤ C2 := by have := mul_le_mul_of_nonneg_left b3 c2p; have := cle pb; linarith
    have B1p : 0 < B1 := lt_of_lt_of_le (mul_pos (by norm_num) (cp pv)) hB1
    have C1p : 0 < C1 := lt_of_lt_of_le (mul_pos (by norm_num) (cp pb)) hC1
    have C2p : 0 < C2 := lt_of_lt_of_le (mul_pos (by norm_num) (cp pb)) hC2
    have A2n : A2 < 0 := lt_of_le_of_lt hA2 (neg_neg_of_pos (mul_pos (by positivity) (cp pq)))
    have A1p : 0 < -A1 := by rw [e1]; have := cp pq; linarith
    refine ⟨?_, ?_, ?_⟩
    · have := mul_pos B1p C2p; have := mul_nonneg C1p.le (neg_nonneg.2 hB2); linarith
    · have h1 : -(pb' * (c ^ 2 / 64 * pq')) ≤ C1 * A2 := by
        have := mul_le_mul_of_nonneg_left hA2' C1p.le
        have := mul_le_mul_of_nonneg_right hC1' (by positivity : 0 ≤ c ^ 2 / 64 * pq')
        linarith
      have h2 : -A1 * (63 / 64 * (c * pb')) ≤ -A1 * C2 := mul_le_mul_of_nonneg_left hC2 A1p.le
      have h3 : 0 < c ^ 2 * (pq' * pb') := by positivity
      have h4 : -A1 * (63 / 64 * (c * pb')) = 63 / 512 * (c ^ 2 * (pq' * pb')) := by rw [e1]; ring
      have h5 : pb' * (c ^ 2 / 64 * pq') = 1 / 64 * (c ^ 2 * (pq' * pb')) := by ring
      linarith
    · have := mul_nonneg A1p.le (neg_nonneg.2 hB2); have := mul_pos B1p (neg_pos.2 A2n); linarith
  obtain ⟨k1, k2, k3⟩ := key pq pv pb e1 e2 e3 e4 e5 e6 a1 a2 a3 a4 b1 b2 b3 b4
  refine ⟨_, _, _, k1, k2, k3, rfl, ?_, ?_, rfl⟩
  · unfold uF; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  · unfold uF; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

set_option maxHeartbeats 800000 in
theorem trF_tab (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (f : W ⊕ (EE Z ⊕ Φ)) (i : M ⊕ G2 Z) : 0 ≤ NN l Z c f ⬝ᵥ xF x l Z c i ∧ (NN l Z c f ⬝ᵥ xF x l Z c i = 0 ↔ ZF Z f i) := by
  classical
  have pp := p_pos P tab
  have cc := D.c0
  have cc1 := D.c1
  have fin : ∀ {r : ℝ} {p : Prop}, (0 < r ∧ ¬ p) ∨ (r = 0 ∧ p) → 0 ≤ r ∧ (r = 0 ↔ p) := fun h => by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a.le, iff_of_false a.ne' b⟩
    · exact ⟨a.ge, iff_of_true a b⟩
  rcases i with m | g
  · have p0 := pp (.inl m)
    rcases f with q | e | F
    · refine fin (.inl ⟨?_, fun h => h⟩)
      have h1 := D.cl {.inr q} (by rw [tab_eq tab]; exact clo_one P _) (.inl m) (by rintro h; cases h)
      show 0 < (al l Z {.inr q} - (c / 8) • al l Z ∅) ⬝ᵥ x (.inl m)
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have := mul_pos cc p0; linarith
    · have v0 : NN l Z c (.inr (.inl e)) ⬝ᵥ xF x l Z c (.inl m) = al l Z e.1 ⬝ᵥ x (.inl m) - c ^ 2 / 64 * (al l Z (mk0 e.1) ⬝ᵥ x (.inl m)) := by
        show (al l Z e.1 - (c ^ 2 / 64) • al l Z (mk0 e.1)) ⬝ᵥ x (.inl m) = _
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      by_cases h : (.inl m : M ⊕ W) ∈ e.1
      · refine fin (.inr ⟨?_, h⟩)
        rw [v0, al_mem' tab h, al_mem' tab (show (.inl m : M ⊕ W) ∈ mk0 e.1 from ⟨h, m, rfl⟩), mul_zero, sub_zero]
      · refine fin (.inl ⟨?_, h⟩)
        have h1 := D.cl e.1 (by obtain ⟨_, _, _, _, h⟩ := e.2; exact h) (.inl m) h
        have h2 := mul_le_mul_of_nonneg_left (al_le P (Z := Z) (mk0 e.1) (.inl m)) (by positivity : 0 ≤ c ^ 2 / 64)
        have h3 := mul_pos cc p0
        have h4 : c ^ 2 * (al l Z ∅ ⬝ᵥ x (.inl m)) ≤ c * (al l Z ∅ ⬝ᵥ x (.inl m)) := by nlinarith
        rw [v0]; linarith
    · exact ⟨P.nn F _, tab F _⟩
  · obtain ⟨-, gbq, gbv⟩ := g.b_spec P tab
    obtain ⟨r, s, t, r0, s0, t0, eu, uq, ue, -⟩ := uF_pos P tab D g
    let ζ : M ⊕ W → ℝ := fun w => (if w = .inr g.q then r else 0) + (if w = g.v then s else 0) + (if w = g.b then t else 0)
    have ζ0 : ∀ w, 0 ≤ ζ w := fun w => by
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · split_ifs; exacts [r0.le, le_rfl]
      · split_ifs; exacts [s0.le, le_rfl]
      · split_ifs; exacts [t0.le, le_rfl]
    have hz : uF x l Z c g = ∑ w, ζ w • x w := by
      rw [eu]; simp only [ζ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have X := wts P tab D ζ0 hz
    have ζq : ζ (.inr g.q) = r := by simp only [ζ, ite_eq_left, ite_eq_right g.vq.symm, ite_eq_right gbq.symm, add_zero]
    have Tp : 0 < off x (al l Z ∅) ζ ∅ := lt_of_lt_of_le (mul_pos (by rw [ζq]; exact r0) (pp (.inr g.q))) (X.one ∅ (.inr g.q) (by simp))
    have oq := X.q0 g.q uq
    have oq' := X.q1 g.q uq.ge
    have oe := (X.e0 g.e ue).trans (mul_le_mul_of_nonneg_left (X.mono _ _ (Set.empty_subset _)) (by positivity))
    have Pq := X.rest ∅ (.inr g.q)
    rw [insert_empty_eq] at Pq
    have Pv := X.rest {.inr g.q} g.v
    rw [Set.pair_comm] at Pv
    have oe : off x (al l Z ∅) ζ {.inr g.q, g.v} ≤ c / 64 * off x (al l Z ∅) ζ ∅ := oe
    set T := off x (al l Z ∅) ζ ∅
    have cT : 0 < c * T := mul_pos cc Tp
    have cT' : c * T ≤ T := by nlinarith
    rcases f with q | e | F
    · by_cases h : g.q = q
      · subst h; exact fin (.inr ⟨uq, rfl⟩)
      · refine fin (.inl ⟨X.qp q ?_, h⟩)
        have := X.one {.inr q} (.inr g.q) (by rintro k; exact h (Sum.inr_injective k)); linarith
    · by_cases h : e = g.e
      · subst h; exact fin (.inr ⟨ue, rfl⟩)
      · refine fin (.inl ⟨X.ep e ?_, h⟩)
        by_cases k : (.inr g.q : M ⊕ W) ∈ e.1
        · obtain ⟨v', h1, h2⟩ := e.at k
          have : g.v ∉ e.1 := by
            rw [h2]; rintro (k | k)
            · exact g.vq k
            · have k : g.v = v' := k
              exact h (Subtype.ext (by rw [h2, ← k]; rfl))
          have := X.one e.1 g.v this; linarith
        · have := X.one e.1 _ k; linarith
    · have v0 : l F ⬝ᵥ uF x l Z c g = r * (l F ⬝ᵥ x (.inr g.q)) + s * (l F ⬝ᵥ x g.v) + t * (l F ⬝ᵥ x g.b) := by rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have a1 := mul_nonneg r0.le (P.nn F (.inr g.q)); have a2 := mul_nonneg s0.le (P.nn F g.v); have a3 := mul_nonneg t0.le (P.nn F g.b)
      show 0 ≤ l F ⬝ᵥ uF x l Z c g ∧ (l F ⬝ᵥ uF x l Z c g = 0 ↔ ∀ w ∈ g.R, Z F w)
      rw [v0]
      refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
      · refine g.all P tab ?_ ?_ ?_
        · exact (tab _ _).1 ((mul_eq_zero.1 (by linarith : r * _ = 0)).resolve_left r0.ne')
        · exact (tab _ _).1 ((mul_eq_zero.1 (by linarith : s * _ = 0)).resolve_left s0.ne')
        · exact (tab _ _).1 ((mul_eq_zero.1 (by linarith : t * _ = 0)).resolve_left t0.ne')
      · rw [(tab _ _).2 (h _ g.hq), (tab _ _).2 (h _ g.hv), (tab _ _).2 (h _ (g.b_spec P tab).1)]; ring

theorem trF_pos (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (i : M ⊕ G2 Z) : 0 < al l Z ∅ ⬝ᵥ xF x l Z c i := by
  have pp := p_pos P tab
  rcases i with m | g
  · exact pp _
  · obtain ⟨r, s, t, r0, s0, t0, eu, -⟩ := uF_pos P tab D g
    show 0 < _ ⬝ᵥ uF x l Z c g
    rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_pos (add_pos (mul_pos r0 (pp _)) (mul_pos s0 (pp _))) (mul_pos t0 (pp _))

set_option maxHeartbeats 1600000 in
/-- AN EXTREME RAY of the truncated cone is a marked sum or a new vertex -/
theorem trF_ext (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) {z : EV 5} (hz : ∀ f, 0 ≤ NN l Z c f ⬝ᵥ z) (ext : ∀ d, (∀ f, NN l Z c f ⬝ᵥ z = 0 → NN l Z c f ⬝ᵥ d = 0) → ∃ r : ℝ, d = r • z) :
    ∃ a : M ⊕ G2 Z → ℝ, (∀ i, 0 ≤ a i) ∧ z = ∑ i, a i • xF x l Z c i := by
  classical
  obtain ⟨ζ, ζ0, eζ⟩ := P.comp z fun F => hz (.inr (.inr F))
  have X := wts P tab D ζ0 eζ
  have pp := p_pos P tab
  have cc := D.c0
  have cc1 := D.c1
  by_cases mW : ∀ q, ζ (.inr q) = 0
  · refine ⟨Sum.elim (fun m => ζ (.inl m)) fun _ => 0, ?_, ?_⟩
    · rintro (m | g); exacts [ζ0 _, le_rfl]
    · rw [eζ, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [mW, xF]
  push Not at mW
  obtain ⟨q, hq⟩ := mW
  have Pp : ∀ w, ζ w ≠ 0 → 0 < ζ w * (al l Z ∅ ⬝ᵥ x w) := fun w h => mul_pos (lt_of_le_of_ne (ζ0 w) h.symm) (pp w)
  have Pq := Pp _ hq
  have Tp : 0 < off x (al l Z ∅) ζ ∅ := lt_of_lt_of_le Pq (X.one ∅ _ (by simp))
  set T := off x (al l Z ∅) ζ ∅ with hT
  have cT : 0 < c * T := mul_pos cc Tp
  have cT' : c * T ≤ T := by nlinarith
  have e0T : ∀ e : EE Z, NN l Z c (.inr (.inl e)) ⬝ᵥ z = 0 → off x (al l Z ∅) ζ e.1 ≤ c / 64 * T := fun e h => (X.e0 e h).trans (mul_le_mul_of_nonneg_left (X.mono _ _ (Set.empty_subset _)) (by positivity))
  -- at most one q and at most one e
  have U1 : ∀ q1 q2, NN l Z c (.inl q1) ⬝ᵥ z = 0 → NN l Z c (.inl q2) ⬝ᵥ z = 0 → q1 = q2 := fun q1 q2 h1 h2 => by
    by_contra ne
    have := X.sub {.inr q1} {.inr q2} ∅ (by rintro w ⟨a, b⟩; exact ne (Sum.inr_injective ((show w = .inr q1 from a).symm.trans b)))
    have := X.q0 q1 h1; have := X.q0 q2 h2; linarith
  have U2 : ∀ e1 e2 : EE Z, NN l Z c (.inr (.inl e1)) ⬝ᵥ z = 0 → NN l Z c (.inr (.inl e2)) ⬝ᵥ z = 0 → e1 = e2 := fun e1 e2 h1 h2 => by
    by_contra ne
    have a1 := X.sub e1.1 e2.1 _ subset_rfl
    by_cases k : ∃ q1, (.inr q1 : M ⊕ W) ∈ e1.1 ∩ e2.1
    · obtain ⟨q1, k1, k2⟩ := k
      obtain ⟨v1, -, g1⟩ := e1.at k1
      obtain ⟨v2, -, g2⟩ := e2.at k2
      have a2 := X.mono (e1.1 ∩ e2.1) {.inr q1} (by
        rintro w ⟨b1, b2⟩
        by_contra wq
        rw [g1] at b1; rw [g2] at b2
        have b1 := b1.resolve_left wq; have b2 := b2.resolve_left wq
        have : v1 = v2 := (show w = v1 from b1).symm.trans b2
        exact ne (Subtype.ext (by rw [g1, g2, this])))
      have := X.q1 q1 (hz _); have := e0T e1 h1; have := e0T e2 h2; linarith
    · push Not at k
      have sb : ∀ e : EE Z, e1.1 ∩ e2.1 ⊆ e.1 → e1.1 ∩ e2.1 ⊆ mk0 e.1 := fun e he w hw => ⟨he hw, by
        rcases w with m | w
        · exact ⟨m, rfl⟩
        · exact absurd hw (k w)⟩
      have b1 := X.e0 e1 h1; have b2 := X.e0 e2 h2
      have c1 := mul_le_mul_of_nonneg_left (X.mono _ _ (sb e1 Set.inter_subset_left)) (by positivity : 0 ≤ c / 64)
      have c2 := mul_le_mul_of_nonneg_left (X.mono _ _ (sb e2 Set.inter_subset_right)) (by positivity : 0 ≤ c / 64)
      have pos : 0 < off x (al l Z ∅) ζ (e1.1 ∩ e2.1) := lt_of_lt_of_le Pq (X.one _ _ (k q))
      have : c * off x (al l Z ∅) ζ (e1.1 ∩ e2.1) ≤ off x (al l Z ∅) ζ (e1.1 ∩ e2.1) := by nlinarith
      linarith
  obtain ⟨a1, ha1⟩ : ∃ a : EV 5, ∀ q1, NN l Z c (.inl q1) ⬝ᵥ z = 0 → NN l Z c (.inl q1) = a := by
    by_cases h : ∃ q1, NN l Z c (.inl q1) ⬝ᵥ z = 0
    · obtain ⟨q1, h⟩ := h; exact ⟨_, fun q2 h2 => by rw [U1 q2 q1 h2 h]⟩
    · exact ⟨0, fun q1 h1 => absurd ⟨q1, h1⟩ h⟩
  obtain ⟨a2, ha2⟩ : ∃ a : EV 5, ∀ e, NN l Z c (.inr (.inl e)) ⬝ᵥ z = 0 → NN l Z c (.inr (.inl e)) = a := by
    by_cases h : ∃ e, NN l Z c (.inr (.inl e)) ⬝ᵥ z = 0
    · obtain ⟨e, h⟩ := h; exact ⟨_, fun e' h2 => by rw [U2 e' e h2 h]⟩
    · exact ⟨0, fun e h1 => absurd ⟨e, h1⟩ h⟩
  have ext' : ∀ d, (∀ F, l F ⬝ᵥ z = 0 → l F ⬝ᵥ d = 0) → (∀ q1, NN l Z c (.inl q1) ⬝ᵥ z = 0 → NN l Z c (.inl q1) ⬝ᵥ d = 0) → (∀ e, NN l Z c (.inr (.inl e)) ⬝ᵥ z = 0 → NN l Z c (.inr (.inl e)) ⬝ᵥ d = 0) → ∃ r : ℝ, d = r • z := fun d h1 h2 h3 => ext d (by
    rintro (q1 | e | F); exacts [h2 q1, h3 e, h1 F])
  -- four independent vectors on the facets of z are too many
  have no4 : ∀ v : Fin 4 → EV 5, LinearIndependent ℝ v → (∀ F, l F ⬝ᵥ z = 0 → ∀ i, l F ⬝ᵥ v i = 0) → False := fun v li hv => nok (k := 2) (by norm_num) li ![a1, a2] (z := z) fun d hd h => by
    exact ext' d (fun F hF => spn0 (hv F hF) hd) (fun q1 h1 => by rw [ha1 q1 h1]; exact h 0) fun e h1 => by rw [ha2 e h1]; exact h 1
  -- the closed set of z
  let s : Set (M ⊕ W) := {v | ∀ F, l F ⬝ᵥ z = 0 → Z F v}
  have supp : ∀ w, ζ w ≠ 0 → w ∈ s := fun w hw F hF => by
    rw [eζ, dotProduct_sum] at hF
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (ζ0 v) (P.nn F v))).1 hF w (Finset.mem_univ w)
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (tab F w).1 ((mul_eq_zero.1 this).resolve_left hw)
  have cls : Clo Z s := fun v hv F hF => hv F fun w hw => hw F hF
  have qs := supp _ hq
  have off0 : ∀ B : Set (M ⊕ W), s ⊆ B → off x (al l Z ∅) ζ B = 0 := fun B h => Finset.sum_eq_zero fun w _ => by
    split_ifs with k
    · rfl
    · rw [show ζ w = 0 by by_contra n; exact k (h (supp w n)), zero_mul]
  by_cases hF : ∃ F, l F ⬝ᵥ z = 0
  swap
  · push Not at hF
    exact (no4 _ ((Pi.basisFun ℝ (Fin 5)).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 4)) fun F h => absurd h (hF F)).elim
  obtain ⟨F0, hF0⟩ := hF
  by_cases h1 : ∃ v ∈ s, v ≠ .inr q
  swap
  · push Not at h1
    have := X.q1 q (hz _)
    rw [off0 {.inr q} (fun w hw => h1 w hw)] at this; linarith
  obtain ⟨v, vs, vq⟩ := h1
  by_cases h2 : ∃ b ∈ s, b ≠ .inr q ∧ b ≠ v
  swap
  · push Not at h2
    have es : s = {.inr q, v} := by
      ext w; constructor
      · intro hw; by_cases k : w = .inr q
        · exact .inl k
        · exact .inr (h2 w hw k)
      · rintro (rfl | rfl); exacts [qs, vs]
    let e : EE Z := ⟨s, q, v, vq, es, cls⟩
    have a1 := X.e1 e (hz _)
    have a2 : ζ (.inr q) * (al l Z ∅ ⬝ᵥ x (.inr q)) ≤ off x (al l Z ∅) ζ (mk0 e.1) := X.one _ _ (by rintro ⟨-, m, h⟩; cases h)
    rw [show off x (al l Z ∅) ζ e.1 = 0 from off0 s subset_rfl] at a1
    have := mul_pos (by positivity : 0 < c ^ 3 / 64) (lt_of_lt_of_le Pq a2)
    linarith
  obtain ⟨b, bs, bq, bv⟩ := h2
  by_cases h3 : ∃ u ∈ s, x u ∉ Submodule.span ℝ (Set.range ![x (.inr q), x v, x b])
  · obtain ⟨u, us, un⟩ := h3
    refine (no4 ![x (.inr q), x v, x b, x u] ?_ fun F hF i => ?_).elim
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_four] at hg
      have hg : g 0 • x (.inr q) + g 1 • x v + g 2 • x b + g 3 • x u = 0 := hg
      have g3 : g 3 = 0 := by
        by_contra k
        apply un
        have : x u = (-(g 3)⁻¹ * g 0) • x (.inr q) + (-(g 3)⁻¹ * g 1) • x v + (-(g 3)⁻¹ * g 2) • x b := by
          have e := congrArg ((g 3)⁻¹ • ·) hg
          simp only [smul_add, smul_smul, inv_mul_cancel₀ k, one_smul, smul_zero] at e
          rw [neg_mul, neg_mul, neg_mul, neg_smul, neg_smul, neg_smul, eq_comm, ← sub_eq_zero, ← neg_eq_zero, ← e]; abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
      rw [g3, zero_smul, add_zero] at hg
      obtain ⟨r1, r2, r3⟩ := ind3 P vq.symm bq.symm bv.symm hg
      intro i; fin_cases i; exacts [r1, r2, r3, g3]
    · fin_cases i; exacts [(tab _ _).2 (qs F hF), (tab _ _).2 (vs F hF), (tab _ _).2 (bs F hF), (tab _ _).2 (us F hF)]
  push Not at h3
  have tw := ridgeR P vq.symm bq.symm bv.symm qs vs bs (R := s) (by rw [tab_eq tab] at cls; exact cls) h3
  simp only [tab] at tw
  have li := li3 (l := l) P vq.symm bq.symm bv.symm
  have li0 : ∀ F, l F ⬝ᵥ z = 0 → ∀ i, l F ⬝ᵥ ![x (.inr q), x v, x b] i = 0 := fun F hF i => by
    fin_cases i; exacts [(tab _ _).2 (qs F hF), (tab _ _).2 (vs F hF), (tab _ _).2 (bs F hF)]
  obtain ⟨q', hq'⟩ : ∃ q', NN l Z c (.inl q') ⬝ᵥ z = 0 := by
    by_contra k; push Not at k
    exact nok (k := 1) (by norm_num) li ![a2] (z := z) fun d hd h => ext' d (fun F hF => spn0 (li0 F hF) hd) (fun q1 h1 => absurd h1 (k q1)) fun e h1 => by rw [ha2 e h1]; exact h 0
  obtain ⟨e, he⟩ : ∃ e, NN l Z c (.inr (.inl e)) ⬝ᵥ z = 0 := by
    by_contra k; push Not at k
    exact nok (k := 1) (by norm_num) li ![a1] (z := z) fun d hd h => ext' d (fun F hF => spn0 (li0 F hF) hd) (fun q1 h1 => by rw [ha1 q1 h1]; exact h 0) fun e h1 => absurd h1 (k e)
  have b1 := X.q0 q' hq'
  have b2 := X.q1 q' (hz _)
  have b3 := e0T e he
  have b4 := X.rest ∅ (.inr q')
  rw [insert_empty_eq] at b4
  have q's : (.inr q' : M ⊕ W) ∈ s := supp _ fun k => by rw [k, zero_mul] at b4; linarith
  have q'e : (.inr q' : M ⊕ W) ∈ e.1 := by by_contra k; have := X.one e.1 _ k; linarith
  obtain ⟨v', vq', ee⟩ := e.at q'e
  have b5 := X.rest {.inr q'} v'
  rw [Set.pair_comm, ← ee] at b5
  have v's : v' ∈ s := supp _ fun k => by rw [k, zero_mul] at b5; linarith
  let g : G2 Z := ⟨q', v', s, vq', q's, v's, by rw [← ee]; obtain ⟨_, _, _, _, h⟩ := e.2; exact h, cls, tw⟩
  have mb := (g.b_spec P tab).1
  have ge : e = g.e := Subtype.ext ee
  obtain ⟨r, r', t, -, -, -, eu, uq, ue, -⟩ := uF_pos P tab D g
  obtain ⟨ρ, hρ⟩ := ext' (uF x l Z c g) (fun F hF => by
    have a1 := (tab _ _).2 (q's F hF); have a2 := (tab _ _).2 (v's F hF); have a3 := (tab _ _).2 (mb F hF)
    rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    show r * (l F ⬝ᵥ x (.inr q')) + r' * (l F ⬝ᵥ x v') + t * (l F ⬝ᵥ x g.b) = 0
    rw [a1, a2, a3]; ring) (fun q1 h1 => by rw [U1 q1 q' h1 hq']; exact uq) fun e' h1 => by rw [U2 e' e h1 he, ge]; exact ue
  have pu := trF_pos P tab D (.inr g)
  rw [show xF x l Z c (.inr g) = uF x l Z c g from rfl, hρ, dotProduct_smul, smul_eq_mul, X.T] at pu
  have ρ0 : 0 < ρ := pos_of_mul_pos_left pu Tp.le
  refine ⟨Pi.single (.inr g) ρ⁻¹, fun i => ?_, ?_⟩
  · rw [Pi.single_apply]; split_ifs; exacts [(inv_pos.2 ρ0).le, le_rfl]
  · rw [Finset.sum_eq_single (.inr g) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    show z = ρ⁻¹ • uF x l Z c g
    rw [hρ, smul_smul, inv_mul_cancel₀ ρ0.ne', one_smul]

/-- each new vertex is on exactly four facets -/
theorem trF_four (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (g : G2 Z) : Nat.card {f // ZF Z f (.inr g)} = 4 := by
  have r2 := g.tw
  have eq : {f | ZF Z f (.inr g)} = insert (.inl g.q) (insert (.inr (.inl g.e)) ((fun F => (.inr (.inr F) : W ⊕ (EE Z ⊕ Φ))) '' {F | ∀ w ∈ g.R, Z F w})) := by
    ext f; rcases f with q | e | F
    · simp [ZF, eq_comm]
    · simp [ZF]
    · simp [ZF]
  show Set.ncard {f | ZF Z f (.inr g)} = 4
  rw [eq, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (fun a b h => by simpa using h), r2]

/-- the vertices are the list -/
theorem trF_comp (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (y : EV 5) (hy : ∀ f, 0 ≤ NN l Z c f ⬝ᵥ y) : ∃ a : M ⊕ G2 Z → ℝ, (∀ i, 0 ≤ a i) ∧ y = ∑ i, a i • xF x l Z c i := by
  have dvd : ∀ d : EV 5, dv (vd d) = d := fun d => by ext a; show d ⬝ᵥ Pi.single a 1 = d a; simp
  have nd : ∀ (φ : Dual ℝ (EV 5)) f, NN l Z c f ⬝ᵥ dv φ = φ (NN l Z c f) := fun φ f => by rw [dotProduct_comm, dv_dot]
  have K := PT4.Pb.cone_add (NN l Z c) (fun D hD => by
      have : dv D = 0 := al0 P tab fun F => by rw [dotProduct_comm, dv_dot]; exact hD (.inr (.inr F))
      ext a; have := congrFun this a; simpa [dv] using this)
    (fun φ => ∃ a : M ⊕ G2 Z → ℝ, (∀ i, 0 ≤ a i) ∧ dv φ = ∑ i, a i • xF x l Z c i)
    ⟨0, fun _ => le_rfl, by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]; rfl⟩
    (fun φ ψ ⟨a, a0, ha⟩ ⟨b, b0, hb⟩ => ⟨a + b, fun i => add_nonneg (a0 i) (b0 i), by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rw [← ha, ← hb]; rfl⟩)
    (fun r φ r0 ⟨a, a0, ha⟩ => ⟨r • a, fun i => mul_nonneg r0.le (a0 i), by
      simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rw [← ha]; rfl⟩)
    (fun φ _ h1 h2 => trF_ext P tab D (fun f => by rw [nd]; exact h1 f) fun d hd => by
      obtain ⟨r, hr⟩ := h2 (vd d) fun f hf => by rw [vd_apply, dotProduct_comm]; exact hd f (by rw [nd]; exact hf)
      exact ⟨r, by rw [← dvd d, hr]; rfl⟩) (vd y) fun f => by rw [vd_apply, dotProduct_comm]; exact hy f
  rwa [dvd] at K

set_option maxHeartbeats 800000 in
/-- THE TRUNCATED POLYTOPE -/
theorem trF_pol (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) : Pol (xF x l Z c) (NN l Z c) := by
  have T := trF_tab P tab D
  have pp := trF_pos P tab D
  have card : ∀ g : G2 Z, Nat.card {f // NN l Z c f ⬝ᵥ xF x l Z c (.inr g) = 0} = 4 := fun g => by
    rw [← trF_four P tab g]; exact Nat.card_congr (Equiv.subtypeEquivRight fun f => (T f _).2)
  refine pol_mix (fun f i => (T f i).1) ⟨_, pp⟩ (trF_comp P tab D) (fun i y hy => ?_) (fun i j r hr => ?_) fun f => ?_
  · rcases i with m | g
    · exact P.kv (.inl m) y fun F hF => hy (.inr (.inr F)) hF
    · obtain ⟨bR, gbq, gbv⟩ := g.b_spec P tab
      obtain ⟨r, s, t, r0, s0, t0, eu, uq, ue, det⟩ := uF_pos P tab D g
      have m := span_clo P (B := g.R) (by have := g.c3; rwa [tab_eq' tab] at this) (z := y) fun F hF => hy (.inr (.inr F)) (((T _ (.inr g)).2).2 fun w hw => (tab _ _).1 (hF w hw))
      rw [← two_span P (by have := g.c3; rwa [tab_eq' tab] at this) (g.tw' tab) g.vq.symm gbq.symm gbv.symm g.hq g.hv bR, Submodule.mem_span_range_iff_exists_fun] at m
      obtain ⟨c', e'⟩ := m
      rw [Fin.sum_univ_three] at e'
      have e' : y = c' 0 • x (.inr g.q) + (c' 1 • x g.v + c' 2 • x g.b) := by rw [← e', add_assoc]; rfl
      set r' := c' 0
      set s' := c' 1
      set t' := c' 2
      have h1 := hy (.inl g.q) uq
      have h2 := hy (.inr (.inl g.e)) ue
      rw [eu] at uq ue
      rw [e'] at h1 h2
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at uq ue h1 h2
      set A1 := NN l Z c (.inl g.q) ⬝ᵥ x (.inr g.q)
      set B1 := NN l Z c (.inl g.q) ⬝ᵥ x g.v
      set C1 := NN l Z c (.inl g.q) ⬝ᵥ x g.b
      set A2 := NN l Z c (.inr (.inl g.e)) ⬝ᵥ x (.inr g.q)
      set B2 := NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.v
      set C2 := NN l Z c (.inr (.inl g.e)) ⬝ᵥ x g.b
      have k1 : (r * s' - r' * s) * r = 0 := by rw [show (r * s' - r' * s) * r = (r * s' - r' * s) * (B1 * C2 - C1 * B2) by rw [← det]]; linear_combination C2 * (r * h1 - r' * uq) - C1 * (r * h2 - r' * ue)
      have k2 : (r * t' - r' * t) * r = 0 := by rw [show (r * t' - r' * t) * r = (r * t' - r' * t) * (B1 * C2 - C1 * B2) by rw [← det]]; linear_combination B1 * (r * h2 - r' * ue) - B2 * (r * h1 - r' * uq)
      have k1 := (mul_eq_zero.1 k1).resolve_right r0.ne'
      have k2 := (mul_eq_zero.1 k2).resolve_right r0.ne'
      refine ⟨r' / r, ?_⟩
      show y = (r' / r) • uF x l Z c g
      rw [eu, e', smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ r0.ne', show r' / r * s = s' by field_simp; linarith, show r' / r * t = t' by field_simp; linarith, add_assoc]
  · have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; have := pp j; rw [hr, dotProduct_zero] at this; exact lt_irrefl _ this
    have same : ∀ f, ZF Z f j ↔ ZF Z f i := fun f => by
      rw [← (T f j).2, ← (T f i).2, hr, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right r0]
    rcases i with m | g <;> rcases j with m' | g'
    · have := P.iv (.inl m) (.inl m') r hr
      rw [Sum.inl_injective this]
    · exact ((same (.inl g'.q)).1 rfl).elim
    · exact ((same (.inl g.q)).2 rfl).elim
    · have q1 : g'.q = g.q := (same (.inl g.q)).2 rfl
      have q2 : g.e = g'.e := (same (.inr (.inl g.e))).2 rfl
      have q3 : g'.v = g.v := by
        have : g'.v ∈ g.e.1 := by rw [q2]; exact .inr rfl
        rcases this with h | h
        · exact absurd (h.trans (by rw [q1])) g'.vq
        · exact h
      have q4 : g'.R = g.R := Set.Subset.antisymm (fun w hw => g.c3 w fun F hF => (same (.inr (.inr F))).2 hF w hw) fun w hw => g'.c3 w fun F hF => (same (.inr (.inr F))).1 hF w hw
      rw [G2.ext' q1 q3 q4]
  · have : (∃ g : G2 Z, ZF Z f (.inr g)) ∨ ∃ F, f = .inr (.inr F) ∧ ∀ q, ¬ Z F (.inr q) := by
      rcases f with q | e | F
      · obtain ⟨F, hF⟩ := on_facet P (.inr q)
        obtain ⟨g, g1, -⟩ := mkF2 P tab ((tab _ _).1 hF)
        exact .inl ⟨g, g1⟩
      · obtain ⟨q, v, -, h, -⟩ := e.2
        obtain ⟨g, -, h⟩ := mkE2 P tab e (q := q) (by rw [h]; exact .inl rfl)
        exact .inl ⟨g, h.symm⟩
      · by_cases k : ∃ q, Z F (.inr q)
        · obtain ⟨q, hq⟩ := k
          obtain ⟨g, -, h⟩ := mkF2 P tab hq
          exact .inl ⟨g, h⟩
        · push Not at k; exact .inr ⟨F, rfl, k⟩
    rcases this with ⟨g, hg⟩ | ⟨F, rfl, hF⟩
    · exact .inl ⟨.inr g, (T f _).2.2 hg, card g⟩
    refine .inr ⟨?_, fun y hy => ?_, fun f' c' hc => ?_⟩
    · obtain ⟨v, hv⟩ := P.nz F
      rcases v with m | q
      · exact ⟨.inl m, hv⟩
      · obtain ⟨F0, h0⟩ := on_facet P (.inr q)
        obtain ⟨g, g1, -⟩ := mkF2 P tab ((tab _ _).1 h0)
        exact ⟨.inr g, lt_of_le_of_ne (T _ _).1 fun k => hF g.q ((T _ _).2.1 k.symm _ g.hq)⟩
    · refine P.kf F y fun v hv => ?_
      rcases v with m | q
      · exact hy (.inl m) hv
      · exact absurd ((tab _ _).1 hv) (hF q)
    · have mm : ∀ a b, ∃ m, Z F (.inl m) ∧ (.inl m : M ⊕ W) ≠ a ∧ (.inl m : M ⊕ W) ≠ b := fun a b => by
        obtain ⟨v, h1, h2, h3⟩ := facet_more P F a b
        rcases v with m | q
        · exact ⟨m, (tab _ _).1 h1, h2, h3⟩
        · exact absurd ((tab _ _).1 h1) (hF q)
      have z : ∀ m, Z F (.inl m) → ZF Z f' (.inl m) := fun m hm => (T f' (.inl m)).2.1 (by
        rw [hc, smul_dotProduct]; show c' • (l F ⬝ᵥ x (.inl m)) = 0; rw [(tab _ _).2 hm, smul_zero])
      rcases f' with q | e | F'
      · obtain ⟨m, h1, -⟩ := mm (.inr q) (.inr q); exact (z m h1).elim
      · obtain ⟨q, v, -, h, -⟩ := e.2
        obtain ⟨m, h1, h2, h3⟩ := mm (.inr q) v
        have : (.inl m : M ⊕ W) ∈ e.1 := z m h1
        rw [h] at this
        rcases this with h | h; exacts [absurd h h2, absurd h h3]
      · rw [P.jf F F' c' hc]

/-- the vertices of a facet without marked vertices are connected -/
theorem connF_face (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) {f0 : W ⊕ (EE Z ⊕ Φ)} (h0 : ∀ m, ¬ ZF Z f0 (.inl m)) {g g' : G2 Z} (hg : ZF Z f0 (.inr g)) (hg' : ZF Z f0 (.inr g')) : Relation.ReflTransGen (Edg (ZF Z)) g g' := by
  have T := trF_tab P tab D
  have K := face_conn (trF_pol P tab D) f0 (fun i hi => by
    rcases i with m | g
    · exact absurd ((T _ _).2.1 hi) (h0 m)
    · rw [← trF_four P tab g]; exact Nat.card_congr (Equiv.subtypeEquivRight fun f => (T f _).2)) ((T f0 (.inr g')).2.2 hg') (.inr g) ((T f0 (.inr g)).2.2 hg)
  have : ∀ j, Relation.ReflTransGen (EdF (xF x l Z c) (NN l Z c) f0) (.inr g) j → ∃ g1, j = .inr g1 ∧ Relation.ReflTransGen (Edg (ZF Z)) g g1 := fun j hj => by
    induction hj with
    | refl => exact ⟨g, rfl, .refl⟩
    | tail _ h ih =>
      rename_i b d _
      obtain ⟨g1, rfl, i2⟩ := ih
      obtain ⟨h1, h2, h3⟩ := h
      rcases d with m | g2
      · exact absurd ((T _ _).2.1 h1) (h0 m)
      · exact ⟨g2, rfl, i2.tail ⟨fun k => h2 (by rw [k]), fun u hu => h3 u fun f a b => (T f u).2.2 (hu f ((T f _).2.1 a) ((T f _).2.1 b))⟩⟩
  obtain ⟨g1, e, h⟩ := this _ K
  rw [Sum.inr_injective e]; exact h

/-- (P2) -/
theorem trF_conn (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (con : (∀ w w', Relation.ReflTransGen (Edg Z) w w') ∧ ∃ w w', Edg Z w w') :
    (∀ g g', Relation.ReflTransGen (Edg (ZF Z)) g g') ∧ ∃ g g', Edg (ZF Z) g g' := by
  have A : ∀ g g' : G2 Z, g.q = g'.q → Relation.ReflTransGen (Edg (ZF Z)) g g' := fun g g' h => connF_face P tab D (f0 := .inl g.q) (fun _ h => h) rfl h.symm
  have S : ∀ q q' : W, Edg Z q q' → ∃ g g' : G2 Z, g.q = q ∧ g'.q = q' ∧ Relation.ReflTransGen (Edg (ZF Z)) g g' := fun q q' ⟨h1, h2⟩ => by
    have n : (.inr q' : M ⊕ W) ≠ .inr q := fun k => h1 (Sum.inr_injective k).symm
    let e : EE Z := ⟨{.inr q, .inr q'}, q, .inr q', n, rfl, fun u hu => h2 u fun f a b => hu f (by rintro _ (rfl | rfl); exacts [a, b])⟩
    obtain ⟨g, g1, g2⟩ := mkE2 P tab e (q := q) (.inl rfl)
    obtain ⟨g', g1', g2'⟩ := mkE2 P tab e (q := q') (.inr rfl)
    exact ⟨g, g', g1, g1', connF_face P tab D (f0 := .inr (.inl e)) (by rintro m (h | h) <;> cases h) g2.symm g2'.symm⟩
  have B : ∀ g : G2 Z, ∀ q', Relation.ReflTransGen (Edg Z) g.q q' → ∀ g' : G2 Z, g'.q = q' → Relation.ReflTransGen (Edg (ZF Z)) g g' := fun g q' h => by
    induction h with
    | refl => exact fun g' h => A _ _ h.symm
    | tail _ h ih =>
      intro g' h'
      obtain ⟨g1, g2, a, b, k⟩ := S _ _ h
      exact ((ih g1 a).trans k).trans (A _ _ (b.trans h'.symm))
  refine ⟨fun g g' => B g _ (con.1 _ _) g' rfl, ?_⟩
  obtain ⟨q, q', h⟩ := con.2
  obtain ⟨g, g', a, b, k⟩ := S q q' h
  rcases k.cases_head with k | ⟨g1, k, -⟩
  · exact absurd (a.symm.trans ((congrArg G2.q k).trans b)) h.1
  · exact ⟨g, g1, k⟩

/-- (P3) -/
theorem trF_p3 (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (G : ∀ a F, (∀ q, ¬ Z F (.inr q)) → Z F (.inl a) → (∃ q, Clo Z {.inr q, .inl a}) ∧ ∀ F', (∀ q, ¬ Z F' (.inr q)) → Z F' (.inl a) → F' = F)
    (a : M) (z : EV 5) (h : ∀ f, ZF Z f (.inl a) → (∃ g, ZF Z f (.inr g)) → NN l Z c f ⬝ᵥ z = 0) : ∃ r : ℝ, z = r • xF x l Z c (.inl a) := by
  classical
  have old : ∀ F, Z F (.inl a) → (∃ q, Z F (.inr q)) → l F ⬝ᵥ z = 0 := fun F hF ⟨q, hq⟩ => by
    obtain ⟨g, -, hg⟩ := mkF2 P tab hq
    exact h (.inr (.inr F)) hF ⟨g, hg⟩
  refine P.kv (.inl a) z fun F hF => ?_
  have hF := (tab _ _).1 hF
  by_cases k : ∃ q, Z F (.inr q)
  · exact old F hF k
  push Not at k
  obtain ⟨⟨q, hq⟩, un⟩ := G a F k hF
  let e : EE Z := ⟨{.inr q, .inl a}, q, .inl a, by simp, rfl, hq⟩
  obtain ⟨g, g1, g2⟩ := mkE2 P tab e (q := q) (.inl rfl)
  have h1 := h (.inr (.inl e)) (show (.inl a : M ⊕ W) ∈ ({.inr q, .inl a} : Set _) from .inr rfl) ⟨g, g2.symm⟩
  have h1 : (al l Z e.1 - (c ^ 2 / 64) • al l Z (mk0 e.1)) ⬝ᵥ z = 0 := h1
  have me : mk0 e.1 = {.inl a} := by
    ext w; constructor
    · rintro ⟨k | k, ⟨m', h'⟩⟩
      · rw [k] at h'; cases h'
      · exact k
    · rintro rfl; exact ⟨.inr rfl, _, rfl⟩
  have h2 : al l Z e.1 ⬝ᵥ z = 0 := by
    rw [al_dot]; refine Finset.sum_eq_zero fun F' _ => ?_
    split_ifs with q'
    · exact old F' (q' _ (.inr rfl)) ⟨q, q' _ (.inl rfl)⟩
    · rfl
  have h3 : al l Z {.inl a} ⬝ᵥ z = l F ⬝ᵥ z := by
    rw [al_dot, Finset.sum_eq_single F (fun F' _ ne => ?_) fun h => absurd (Finset.mem_univ _) h, ite_eq_left (by rintro _ rfl; exact hF)]
    split_ifs with q'
    · by_cases k' : ∃ q, Z F' (.inr q)
      · exact old F' (q' _ rfl) k'
      · push Not at k'; exact absurd (un F' k' (q' _ rfl)) ne
    · rfl
  rw [sub_dotProduct, smul_dotProduct, h2, me, h3, zero_sub, neg_eq_zero, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by have := D.c0; positivity)

end

section

variable [Fintype M] [Fintype W] [Fintype Φ] {s : Type} {E H : Finset (MvPolynomial s ℚ)} {x : Basic E H → M ⊕ W → EV 5} {l : Basic E H → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} {c : Basic E H → ℝ}

theorem xF_reg (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a) (cr : Reg E H c) (i : M ⊕ G2 Z) (a : Fin 5) : Reg E H fun y => xF (x y) (l y) Z (c y) i a := by
  rcases i with m | g
  · exact xr _ a
  · have d : ∀ f v, Reg E H fun y => NN (l y) Z (c y) f ⬝ᵥ x y v := fun f v => Reg.dot (NN_reg lr cr f) (xr v)
    exact Reg.add (Reg.add (Reg.mul (Reg.sub (Reg.mul (d _ _) (d _ _)) (Reg.mul (d _ _) (d _ _))) (xr _ a)) (Reg.mul (Reg.sub (Reg.mul (d _ _) (d _ _)) (Reg.mul (d _ _) (d _ _))) (xr _ a))) (Reg.mul (Reg.sub (Reg.mul (d _ _) (d _ _)) (Reg.mul (d _ _) (d _ _))) (xr _ a))

/-- THE TRUNCATION OF EVERY POLYTOPE WITH MARKED VERTICES, under (G1) and (G2) -/
theorem trF_top (ne : (Basic E H).Nonempty) (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y F v, l y F ⬝ᵥ x y v = 0 ↔ Z F v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a)
    (con : (∀ w w', Relation.ReflTransGen (Edg Z) w w') ∧ ∃ w w', Edg Z w w') (G : ∀ a F, (∀ q, ¬ Z F (.inr q)) → Z F (.inl a) → (∃ q, Clo Z {.inr q, .inl a}) ∧ ∀ F', (∀ q, ¬ Z F' (.inr q)) → Z F' (.inl a) → F' = F) :
    ∃ c : Basic E H → ℝ, TopFam (D := 3) E H (fun y => xF (x y) (l y) Z (c y)) (fun y => NN (l y) Z (c y)) (ZF Z) := by
  obtain ⟨c, cr, D⟩ := dep_reg P tab xr lr
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
  exact ⟨c, fun y => trF_pol (P y) (tab y) (D y), fun y f v => (trF_tab (P y) (tab y) (D y) f v).2, xF_reg xr lr cr, NN_reg lr cr, fun g => trF_four (P y0) (tab y0) g, trF_conn (P y0) (tab y0) (D y0) con, fun y a z h => trF_p3 (P y) (tab y) (D y) G a z h⟩

end

/-- a face with marked vertices only stays a face -/
theorem ZF_clo {Z : Φ → M ⊕ W → Prop} {ρ : Set M} (h : ∀ v, (∀ f, (∀ a ∈ ρ, Z f (.inl a)) → Z f v) → v ∈ Sum.inl '' ρ) : ∀ v, (∀ f, (∀ a ∈ ρ, ZF Z f (.inl a)) → ZF Z f v) → v ∈ (Sum.inl '' ρ : Set (M ⊕ G2 Z)) := fun v hv => by
  rcases v with m | g
  · obtain ⟨a, ha, e⟩ := h (.inl m) fun F hF => hv (.inr (.inr F)) hF
    exact ⟨a, ha, by rw [Sum.inl_injective e]⟩
  · obtain ⟨a, -, e⟩ := h (.inr g.q) fun F hF => hv (.inr (.inr F)) hF _ g.hq
    cases e

end PT4.Jc

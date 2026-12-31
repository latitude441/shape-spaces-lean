/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The polytope over one polygon, with three cuts at each corner

=== HAND PROOF
Let `F_k` be the vertices of a convex `n`-gon, `w_k = (1, F_k)`, and `l_k` the form of the edge `{k, k+1}`. A flag `g` is a vertex `k` with a neighbour `j`. At a corner write `z = (z_0 - a - b) w_k + a w_j + b w_j'` with the two neighbours `j`, `j'` of `k`. The polytope lies in the space of the `(u, a', b')`, `u ∈ R^3`, and has the forms
`l_k(u)`; `4(a+b) - (a'+b')` for each vertex `k`; `8/3 a + 8 b - (a'+b')` for each flag; `a'`; `b'`; `u_0 - a' - b'`. Its vertices are the `(w_k, 0, 0)` and, for each flag and each of the two sides, an outer one (`5/8 w_k + 3/8 w_j`) and an inner one (`3/4 w_k + 3/16 w_j + 1/16 w_j'`).
The values of the forms at the vertices follow from `a + b ≥ 1` at each vertex that is not `k`. The cone: a vector on one of the lines of a corner is a sum of two neighbouring points (`CQ_sd`, `CQ_md`), a vector on an edge is a sum of its two outer points (`CQ_ed`); by subtraction of a vertex each vector that satisfies all conditions at its own height is a sum of the points (`CQ_all`), and from each vector that satisfies them at a smaller height `c`
a part of height `c` can be split off (`CQ_part`). Each form is determined by the vertices on it, and each vertex by the forms that vanish at it (`hub_pol`).

=== FIDELITY
This is the polytope of Lemma 8.18 of the text in homogeneous coordinates: `a + b` there is `a' + b'` here, and the four vertices of a corner are `(3/8, 0)`, `(3/16, 1/16)`, `(1/16, 3/16)`, `(0, 3/8)`. It is a step and no printed statement.
-/

open Module Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV Pol)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon)

/-! ## 1. The frame of a flag -/

/-- the neighbour of the vertex of a flag that is not on its edge -/
def oq {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i - 1
  | .sr i => -i + 1
/-- the other flag with the same vertex -/
def fl {n : ℕ} : DihedralGroup n → DihedralGroup n
  | .r i => .sr (-i)
  | .sr i => .r (-i)
/-- the other flag with the same edge -/
def fe {n : ℕ} : DihedralGroup n → DihedralGroup n
  | .r i => .sr (-i - 1)
  | .sr i => .r (-i - 1)

theorem fl_vals {n : ℕ} (g : DihedralGroup n) : vx (fl g) = vx g ∧ ot (fl g) = oq g ∧ oq (fl g) = ot g := by
  rcases g with i | i
  · refine ⟨neg_neg i, ?_, ?_⟩
    · show - -i - 1 = i - 1; rw [neg_neg]
    · show - -i + 1 = i + 1; rw [neg_neg]
  · exact ⟨rfl, rfl, rfl⟩

theorem ends {n : ℕ} (g : DihedralGroup n) : (vx g = ex g ∧ ot g = ex g + 1) ∨ (vx g = ex g + 1 ∧ ot g = ex g) := by
  rcases g with i | i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(sub_add_cancel _ _).symm, rfl⟩

theorem vx_eq {n : ℕ} {g g' : DihedralGroup n} (h : vx g = vx g') : g' = g ∨ g' = fl g := by
  rcases g with i | i <;> rcases g' with j | j
  · exact Or.inl (congrArg _ (show j = i from h.symm))
  · refine Or.inr ?_
    show DihedralGroup.sr j = .sr (-i); rw [show i = -j from h, neg_neg]
  · refine Or.inr ?_
    show DihedralGroup.r j = .r (-i); rw [show -i = j from h]
  · exact Or.inl (congrArg _ (neg_injective (show -j = -i from h.symm)))

theorem ex_eq {n : ℕ} {g g' : DihedralGroup n} (h : ex g = ex g') : g' = g ∨ g' = fe g := by
  rcases g with i | i <;> rcases g' with j | j
  · exact Or.inl (congrArg _ (show j = i from h.symm))
  · refine Or.inr ?_
    show DihedralGroup.sr j = .sr (-i - 1); rw [show i = -j - 1 from h]; congr 1; ring
  · refine Or.inr ?_
    show DihedralGroup.r j = .r (-i - 1); rw [show -i - 1 = j from h]
  · refine Or.inl (congrArg _ ?_)
    have h : -i - 1 = -j - 1 := h
    linear_combination h

section
variable {n : ℕ} [NeZero n] {F : ZMod n → Fin 2 → ℝ} {l : ZMod n → EV 3}

noncomputable def bb (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) (k : ZMod n) : EV 3 := (l (k - 1) ⬝ᵥ fh F (k + 1))⁻¹ • l (k - 1)
noncomputable def gg (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) (k : ZMod n) : EV 3 := (l k ⬝ᵥ fh F (k - 1))⁻¹ • l k
/-- the coordinate along the edge of the flag -/
noncomputable def al (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) : DihedralGroup n → EV 3
  | .r i => bb F l i
  | .sr i => gg F l (-i)
/-- the coordinate along the other edge -/
noncomputable def ar (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) : DihedralGroup n → EV 3
  | .r i => gg F l i
  | .sr i => bb F l (-i)

theorem al_fl (g : DihedralGroup n) : al F l (fl g) = ar F l g ∧ ar F l (fl g) = al F l g := by
  rcases g with i | i
  · constructor
    · show gg F l (- -i) = gg F l i; rw [neg_neg]
    · show bb F l (- -i) = bb F l i; rw [neg_neg]
  · exact ⟨rfl, rfl⟩

theorem mm_al (g : DihedralGroup n) (z : EV 3) : mm F l (vx g) ⬝ᵥ z = al F l g ⬝ᵥ z + ar F l g ⬝ᵥ z := by
  have e : ∀ k, mm F l k = bb F l k + gg F l k := fun _ => rfl
  rw [e, add_dotProduct]
  rcases g with i | i
  · rfl
  · exact add_comm _ _

variable (hn : 3 ≤ n) (h : PolyD F l)
include hn h

theorem bg (k : ZMod n) : (bb F l k ⬝ᵥ fh F k = 0 ∧ bb F l k ⬝ᵥ fh F (k + 1) = 1 ∧ bb F l k ⬝ᵥ fh F (k - 1) = 0) ∧
    gg F l k ⬝ᵥ fh F k = 0 ∧ gg F l k ⬝ᵥ fh F (k + 1) = 0 ∧ gg F l k ⬝ᵥ fh F (k - 1) = 1 := by
  obtain ⟨p1, p2⟩ := nb_pos hn h k
  obtain ⟨z1, z2, z3⟩ := l_zero hn h k
  have z4 := (l_zero hn h (k - 1)).1
  simp only [bb, gg, smul_dotProduct, smul_eq_mul]
  rw [z1, z2, z3, z4]
  exact ⟨⟨mul_zero _, inv_mul_cancel₀ p1.ne', mul_zero _⟩, mul_zero _, mul_zero _, inv_mul_cancel₀ p2.ne'⟩

theorem fac (g : DihedralGroup n) : (al F l g ⬝ᵥ fh F (vx g) = 0 ∧ al F l g ⬝ᵥ fh F (ot g) = 1 ∧ al F l g ⬝ᵥ fh F (oq g) = 0) ∧
    ar F l g ⬝ᵥ fh F (vx g) = 0 ∧ ar F l g ⬝ᵥ fh F (ot g) = 0 ∧ ar F l g ⬝ᵥ fh F (oq g) = 1 := by
  rcases g with i | i
  · exact bg hn h i
  · obtain ⟨⟨a, b, c⟩, d, e, f⟩ := bg hn h (-i)
    exact ⟨⟨d, f, e⟩, a, c, b⟩

theorem frame (g : DihedralGroup n) (z : EV 3) : z = (z 0 - al F l g ⬝ᵥ z - ar F l g ⬝ᵥ z) • fh F (vx g) + (al F l g ⬝ᵥ z) • fh F (ot g) + (ar F l g ⬝ᵥ z) • fh F (oq g) := by
  have e : ∀ k, z = (z 0 - bb F l k ⬝ᵥ z - gg F l k ⬝ᵥ z) • fh F k + (bb F l k ⬝ᵥ z) • fh F (k + 1) + (gg F l k ⬝ᵥ z) • fh F (k - 1) := fun k => by
    have r := rep3 hn h k z
    rw [mm_dot] at r
    have e1 : bb F l k ⬝ᵥ z = (l (k - 1) ⬝ᵥ fh F (k + 1))⁻¹ * (l (k - 1) ⬝ᵥ z) := by rw [bb, smul_dotProduct, smul_eq_mul]
    have e2 : gg F l k ⬝ᵥ z = (l k ⬝ᵥ fh F (k - 1))⁻¹ * (l k ⬝ᵥ z) := by rw [gg, smul_dotProduct, smul_eq_mul]
    rw [e1, e2, sub_sub]; exact r
  rcases g with i | i
  · exact e i
  · have := e (-i)
    refine this.trans ?_
    show _ = (z 0 - gg F l (-i) ⬝ᵥ z - bb F l (-i) ⬝ᵥ z) • fh F (-i) + (gg F l (-i) ⬝ᵥ z) • fh F (-i - 1) + (bb F l (-i) ⬝ᵥ z) • fh F (-i + 1)
    module

theorem al_nn (g : DihedralGroup n) {z : EV 3} (hz : ∀ k, 0 ≤ l k ⬝ᵥ z) : 0 ≤ al F l g ⬝ᵥ z ∧ 0 ≤ ar F l g ⬝ᵥ z := by
  have b0 : ∀ k, 0 ≤ bb F l k ⬝ᵥ z := fun k => by rw [bb, smul_dotProduct, smul_eq_mul]; exact mul_nonneg (inv_pos.2 (nb_pos hn h k).1).le (hz _)
  have g0 : ∀ k, 0 ≤ gg F l k ⬝ᵥ z := fun k => by rw [gg, smul_dotProduct, smul_eq_mul]; exact mul_nonneg (inv_pos.2 (nb_pos hn h k).2).le (hz _)
  rcases g with i | i
  exacts [⟨b0 _, g0 _⟩, ⟨g0 _, b0 _⟩]

theorem ar_ex (g : DihedralGroup n) (z : EV 3) : ar F l g ⬝ᵥ z = 0 ↔ l (ex g) ⬝ᵥ z = 0 := by
  rcases g with i | i
  · show gg F l i ⬝ᵥ z = 0 ↔ l i ⬝ᵥ z = 0
    rw [gg, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero (nb_pos hn h i).2.ne')]
  · show bb F l (-i) ⬝ᵥ z = 0 ↔ l (-i - 1) ⬝ᵥ z = 0
    rw [bb, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero (nb_pos hn h (-i)).1.ne')]

/-- a form is fixed by its values at the vertex and its two neighbours -/
theorem vec_eq (g : DihedralGroup n) {η θ : EV 3} (h1 : η ⬝ᵥ fh F (vx g) = θ ⬝ᵥ fh F (vx g)) (h2 : η ⬝ᵥ fh F (ot g) = θ ⬝ᵥ fh F (ot g)) (h3 : η ⬝ᵥ fh F (oq g) = θ ⬝ᵥ fh F (oq g)) : η = θ := by
  refine dotProduct_eq _ _ fun z => ?_
  rw [frame hn h g z]
  simp only [dotProduct_add, dotProduct_smul, h1, h2, h3]

/-! ## 2. The points and the forms in the plane -/

omit hn h in
/-- the outer (true) and the inner (false) point of a flag -/
noncomputable def QQ (F : ZMod n → Fin 2 → ℝ) (g : DihedralGroup n) : Bool → EV 3
  | true => (5 / 8 : ℝ) • fh F (vx g) + (3 / 8 : ℝ) • fh F (ot g)
  | false => (3 / 4 : ℝ) • fh F (vx g) + (3 / 16 : ℝ) • fh F (ot g) + (1 / 16 : ℝ) • fh F (oq g)

omit hn h in
theorem QQ_t (a : EV 3) (g : DihedralGroup n) : a ⬝ᵥ QQ F g true = 5 / 8 * (a ⬝ᵥ fh F (vx g)) + 3 / 8 * (a ⬝ᵥ fh F (ot g)) := by
  simp only [QQ, dotProduct_add, dotProduct_smul, smul_eq_mul]
omit hn h in
theorem QQ_f (a : EV 3) (g : DihedralGroup n) : a ⬝ᵥ QQ F g false = 3 / 4 * (a ⬝ᵥ fh F (vx g)) + 3 / 16 * (a ⬝ᵥ fh F (ot g)) + 1 / 16 * (a ⬝ᵥ fh F (oq g)) := by
  simp only [QQ, dotProduct_add, dotProduct_smul, smul_eq_mul]
omit hn h in
theorem QQ_0 (g : DihedralGroup n) (b : Bool) : QQ F g b 0 = 1 := by
  cases b <;> simp [QQ, fh] <;> norm_num

omit hn h in
/-- the names of the forms that come from the plane: edges, vertices, flags -/
abbrev In (n : ℕ) := ZMod n ⊕ ZMod n ⊕ DihedralGroup n
omit hn h in
noncomputable def ph (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) : In n → EV 3
  | .inl k => l k
  | .inr (.inl k) => (4 : ℝ) • mm F l k
  | .inr (.inr g) => (8 / 3 : ℝ) • al F l g + (8 : ℝ) • ar F l g
omit hn h in
def rr : In n → ℝ
  | .inl _ => 0
  | .inr _ => 1

omit hn h in
theorem ph_m (k : ZMod n) (z : EV 3) : ph F l (.inr (.inl k)) ⬝ᵥ z = 4 * (mm F l k ⬝ᵥ z) := by simp only [ph, smul_dotProduct, smul_eq_mul]
omit hn h in
theorem ph_s (g : DihedralGroup n) (z : EV 3) : ph F l (.inr (.inr g)) ⬝ᵥ z = 8 / 3 * (al F l g ⬝ᵥ z) + 8 * (ar F l g ⬝ᵥ z) := by
  simp only [ph, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- the coordinates of the two points in the frame of their flag -/
theorem QQ_al (g : DihedralGroup n) : al F l g ⬝ᵥ QQ F g true = 3 / 8 ∧ ar F l g ⬝ᵥ QQ F g true = 0 ∧ al F l g ⬝ᵥ QQ F g false = 3 / 16 ∧ ar F l g ⬝ᵥ QQ F g false = 1 / 16 := by
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := fac hn h g
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [QQ_t, a, b]; norm_num
  · rw [QQ_t, d, e]; norm_num
  · rw [QQ_f, a, b, c]; norm_num
  · rw [QQ_f, d, e, f]; norm_num

omit hn h in
/-- which vertex lies on which facet -/
def ZZ : In n ⊕ Option ℤˣ → ZMod n ⊕ ((DihedralGroup n × ℤˣ) × Bool) → Prop
  | .inl (.inl k), .inl j => j = k ∨ j = k + 1
  | .inl (.inr (.inl k)), .inl j => j = k
  | .inl (.inr (.inr g)), .inl j => j = vx g
  | .inr (some _), .inl _ => True
  | .inr none, .inl _ => False
  | .inl (.inl k), .inr v => v.2 = true ∧ ex v.1.1 = k
  | .inl (.inr (.inl k)), .inr v => v.2 = false ∧ vx v.1.1 = k
  | .inl (.inr (.inr g)), .inr v => v.1.1 = g
  | .inr (some e), .inr v => v.1.2 = e
  | .inr none, .inr _ => True

theorem ph_fh (i : In n) (j : ZMod n) : 0 ≤ ph F l i ⬝ᵥ fh F j ∧ (ph F l i ⬝ᵥ fh F j = 0 ↔ ZZ (.inl i) (.inl j)) := by
  rcases i with k | k | g
  · exact h.nn k j
  · rw [ph_m]
    by_cases q : j = k
    · subst q; rw [mm_self hn h, mul_zero]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · have := mm_ge hn h q
      exact ⟨by linarith, iff_of_false (by linarith) q⟩
  · rw [ph_s]
    by_cases q : j = vx g
    · subst q
      rw [(fac hn h g).1.1, (fac hn h g).2.1, mul_zero, mul_zero, add_zero]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · have a := mm_ge hn h q
      rw [mm_al] at a
      obtain ⟨b, c⟩ := al_nn hn h g (z := fh F j) fun k => (h.nn k j).1
      exact ⟨by linarith, iff_of_false (by linarith) q⟩

theorem ph_QQ (i : In n) (g : DihedralGroup n) (e : ℤˣ) (b : Bool) : 0 ≤ ph F l i ⬝ᵥ QQ F g b - rr i ∧ (ph F l i ⬝ᵥ QQ F g b - rr i = 0 ↔ ZZ (.inl i) (.inr ((g, e), b))) := by
  obtain ⟨t1, t2, t3, t4⟩ := QQ_al hn h g
  have big : ∀ f : EV 3, (∀ j, 0 ≤ f ⬝ᵥ fh F j) → 5 / 8 * (f ⬝ᵥ fh F (vx g)) ≤ f ⬝ᵥ QQ F g b := fun f hf => by
    have a0 := hf (vx g); have a1 := hf (ot g); have a2 := hf (oq g)
    cases b
    · rw [QQ_f]; linarith
    · rw [QQ_t]; linarith
  rcases i with k | k | g'
  · -- edges
    show 0 ≤ l k ⬝ᵥ QQ F g b - 0 ∧ (l k ⬝ᵥ QQ F g b - 0 = 0 ↔ b = true ∧ ex g = k)
    rw [sub_zero]
    have a0 := h.nn k (vx g); have a1 := h.nn k (ot g); have a2 := h.nn k (oq g)
    have two : l k ⬝ᵥ fh F (vx g) = 0 → l k ⬝ᵥ fh F (ot g) = 0 → ex g = k := fun h1 h2 => by
      have a' := a0.2.1 h1; have b' := a1.2.1 h2
      have : (ex g = k ∨ ex g = k + 1) ∧ (ex g + 1 = k ∨ ex g + 1 = k + 1) := by
        rcases ends g with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at a' <;> rw [e2] at b'
        exacts [⟨a', b'⟩, ⟨b', a'⟩]
      rcases this with ⟨r | r, r' | r'⟩
      · exact r
      · exact r
      · exact absurd r' (fun e => two_ne hn (by linear_combination e - r))
      · exact add_right_cancel r'
    cases b
    · rw [QQ_f]
      refine ⟨by linarith [a0.1, a1.1, a2.1], iff_of_false (fun q => ?_) (by simp)⟩
      have h1 : l k ⬝ᵥ fh F (vx g) = 0 := by linarith [a0.1, a1.1, a2.1]
      have h2 : l k ⬝ᵥ fh F (ot g) = 0 := by linarith [a0.1, a1.1, a2.1]
      have h3 : l k ⬝ᵥ fh F (oq g) = 0 := by linarith [a0.1, a1.1, a2.1]
      rw [← two h1 h2, ← ar_ex hn h, (fac hn h g).2.2.2] at h3
      exact one_ne_zero h3
    · rw [QQ_t]
      refine ⟨by linarith [a0.1, a1.1], fun q => ⟨rfl, two (by linarith [a0.1, a1.1]) (by linarith [a0.1, a1.1])⟩, fun q => ?_⟩
      rw [← q.2, (ar_ex hn h g _).1 (fac hn h g).2.1, (ar_ex hn h g _).1 (fac hn h g).2.2.1]; ring
  · -- vertices
    show 0 ≤ ph F l (.inr (.inl k)) ⬝ᵥ QQ F g b - 1 ∧ (ph F l (.inr (.inl k)) ⬝ᵥ QQ F g b - 1 = 0 ↔ b = false ∧ vx g = k)
    rw [ph_m]
    by_cases q : vx g = k
    · subst q
      rw [mm_al]
      cases b
      · rw [t3, t4]; norm_num
      · rw [t1, t2]; norm_num
    · have a := mm_ge hn h q
      have b1 := big (mm F l k) fun j => mm_nn hn h k fun i => (h.nn i j).1
      exact ⟨by linarith, iff_of_false (by linarith) fun r => q r.2⟩
  · -- flags
    show 0 ≤ ph F l (.inr (.inr g')) ⬝ᵥ QQ F g b - 1 ∧ (ph F l (.inr (.inr g')) ⬝ᵥ QQ F g b - 1 = 0 ↔ g = g')
    rw [ph_s]
    by_cases q : g = g'
    · subst q
      cases b
      · rw [t3, t4]; norm_num
      · rw [t1, t2]; norm_num
    by_cases q' : vx g = vx g'
    · obtain rfl : g' = fl g := (vx_eq q').resolve_left (Ne.symm q)
      rw [(al_fl g).1, (al_fl g).2]
      cases b
      · rw [t3, t4]; exact ⟨by norm_num, iff_of_false (by norm_num) q⟩
      · rw [t1, t2]; exact ⟨by norm_num, iff_of_false (by norm_num) q⟩
    · have a := mm_ge hn h q'
      rw [mm_al] at a
      have c1 := big (al F l g') fun j => (al_nn hn h g' fun i => (h.nn i j).1).1
      have c2 := big (ar F l g') fun j => (al_nn hn h g' fun i => (h.nn i j).1).2
      have d1 := (al_nn hn h g' (z := fh F (vx g)) fun i => (h.nn i _).1)
      exact ⟨by linarith, iff_of_false (by linarith) q⟩

/-! ## 3. The decomposition -/

omit hn h in
/-- a sum of the points with factors `≥ 0` -/
def CQ (F : ZMod n → Fin 2 → ℝ) (z : EV 3) : Prop := ∃ p : DihedralGroup n × Bool → ℝ, (∀ w, 0 ≤ p w) ∧ z = ∑ w, p w • QQ F w.1 w.2

omit hn h in
theorem CQ.add {z z' : EV 3} (a : CQ F z) (b : CQ F z') : CQ F (z + z') := by
  obtain ⟨p, p0, rfl⟩ := a; obtain ⟨p', p0', rfl⟩ := b
  exact ⟨p + p', fun g => add_nonneg (p0 g) (p0' g), by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
omit hn h in
theorem CQ.one {t : ℝ} (t0 : 0 ≤ t) (g : DihedralGroup n) (b : Bool) : CQ F (t • QQ F g b) := by
  classical
  refine ⟨Pi.single (g, b) t, fun g' => by rw [Pi.single_apply]; split_ifs; exacts [t0, le_rfl], ?_⟩
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
omit hn h in
theorem CQ.smul {z : EV 3} {t : ℝ} (t0 : 0 ≤ t) (a : CQ F z) : CQ F (t • z) := by
  obtain ⟨p, p0, rfl⟩ := a
  exact ⟨fun g => t * p g, fun g => mul_nonneg t0 (p0 g), by rw [Finset.smul_sum]; simp only [smul_smul]⟩

/-- on the line of a flag -/
theorem CQ_sd (g : DihedralGroup n) {z : EV 3} (a0 : 0 ≤ ar F l g ⬝ᵥ z) (a1 : 3 * (ar F l g ⬝ᵥ z) ≤ al F l g ⬝ᵥ z) :
    CQ F (z - (z 0 - (8 / 3 * (al F l g ⬝ᵥ z) + 8 * (ar F l g ⬝ᵥ z))) • fh F (vx g)) := by
  have r := frame hn h g z
  generalize al F l g ⬝ᵥ z = a at *
  generalize ar F l g ⬝ᵥ z = b at *
  generalize z 0 = t at *
  have : z - (t - (8 / 3 * a + 8 * b)) • fh F (vx g) = (8 / 3 * (a - 3 * b)) • QQ F g true + (16 * b) • QQ F g false := by
    rw [r]; simp only [QQ]; module
  rw [this]
  exact (CQ.one (by linarith) _ _).add (CQ.one (by linarith) _ _)

/-- on the line of a vertex -/
theorem CQ_md (g : DihedralGroup n) {z : EV 3} (a0 : ar F l g ⬝ᵥ z ≤ 3 * (al F l g ⬝ᵥ z)) (a1 : al F l g ⬝ᵥ z ≤ 3 * (ar F l g ⬝ᵥ z)) :
    CQ F (z - (z 0 - 4 * (al F l g ⬝ᵥ z + ar F l g ⬝ᵥ z)) • fh F (vx g)) := by
  have r := frame hn h g z
  generalize al F l g ⬝ᵥ z = a at *
  generalize ar F l g ⬝ᵥ z = b at *
  generalize z 0 = t at *
  obtain ⟨e1, e2, e3⟩ := fl_vals g
  have : z - (t - 4 * (a + b)) • fh F (vx g) = (6 * a - 2 * b) • QQ F g false + (6 * b - 2 * a) • QQ F (fl g) false := by
    rw [r]; simp only [QQ, e1, e2, e3]; module
  rw [this]
  exact (CQ.one (by linarith) _ _).add (CQ.one (by linarith) _ _)

/-- on the edge k -/
theorem CQ_ed (k : ZMod n) {z : EV 3} (hk : l k ⬝ᵥ z = 0) (h1 : z 0 ≤ ph F l (.inr (.inr (.r k))) ⬝ᵥ z) (h2 : z 0 ≤ ph F l (.inr (.inr (.sr (-k - 1)))) ⬝ᵥ z) : CQ F z := by
  obtain ⟨a, b, rfl⟩ := h.pl k z hk
  have e0 : (a • fh F k + b • fh F (k + 1)) 0 = a + b := by simp [fh]
  have v1 : vx (.sr (-k - 1) : DihedralGroup n) = k + 1 := by show -(-k - 1) = k + 1; ring
  have v2 : ot (.sr (-k - 1) : DihedralGroup n) = k := by show -(-k - 1) - 1 = k; ring
  obtain ⟨⟨a1, a2, -⟩, a3, a4, -⟩ := fac hn h (.r k)
  obtain ⟨⟨b1, b2, -⟩, b3, b4, -⟩ := fac hn h (.sr (-k - 1))
  rw [v1] at b1 b3; rw [v2] at b2 b4
  change al F l (.r k) ⬝ᵥ fh F k = 0 at a1; change al F l (.r k) ⬝ᵥ fh F (k + 1) = 1 at a2
  change ar F l (.r k) ⬝ᵥ fh F k = 0 at a3; change ar F l (.r k) ⬝ᵥ fh F (k + 1) = 0 at a4
  rw [ph_s, e0] at h1 h2
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, a1, a2, a3, a4, b1, b2, b3, b4] at h1 h2
  have : a • fh F k + b • fh F (k + 1) = ((5 * a - 3 * b) / 2) • QQ F (.r k) true + ((5 * b - 3 * a) / 2) • QQ F (.sr (-k - 1)) true := by
    have e1 : QQ F (.r k) true = (5 / 8 : ℝ) • fh F k + (3 / 8 : ℝ) • fh F (k + 1) := rfl
    have e2 : QQ F (.sr (-k - 1)) true = (5 / 8 : ℝ) • fh F (k + 1) + (3 / 8 : ℝ) • fh F k := by simp only [QQ, v1, v2]
    rw [e1, e2]; module
  rw [this]
  exact (CQ.one (by linarith) _ _).add (CQ.one (by linarith) _ _)

/-- the polygon of the 4n points -/
theorem CQ_all {z : EV 3} (hz : ∀ i, rr i * z 0 ≤ ph F l i ⬝ᵥ z) : CQ F z := by
  classical
  let φ : In n → EV 3 → ℝ := fun i z => ph F l i ⬝ᵥ z - rr i * z 0
  let v := QQ F (.r 0) true
  have v0 : v 0 = 1 := QQ_0 _ _
  have φs : ∀ i t, φ i (z - t • v) = φ i z - t * φ i v := fun i t => by
    simp only [φ, dotProduct_sub, dotProduct_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]; ring
  have φz : ∀ i, 0 ≤ φ i z := fun i => sub_nonneg.2 (hz i)
  have φv : ∀ i, 0 ≤ φ i v ∧ (φ i v = 0 ↔ ZZ (.inl i) (.inr (((.r 0 : DihedralGroup n), 1), true))) := fun i => by
    show 0 ≤ ph F l i ⬝ᵥ v - rr i * v 0 ∧ (ph F l i ⬝ᵥ v - rr i * v 0 = 0 ↔ _)
    rw [v0, mul_one]; exact ph_QQ hn h i _ _ _
  let S := Finset.univ.filter fun i => 0 < φ i v
  have hS : S.Nonempty := ⟨.inl 1, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_ne (φv (.inl 1)).1 fun e => one_ne hn ((φv (.inl 1)).2.1 e.symm).2.symm⟩
  obtain ⟨i0, hi0, mn⟩ := S.exists_min_image (fun i => φ i z / φ i v) hS
  have p0 : 0 < φ i0 v := (Finset.mem_filter.1 hi0).2
  obtain ⟨t, ht⟩ : ∃ t, t = φ i0 z / φ i0 v := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (φz _) p0.le
  have nn : ∀ i, 0 ≤ φ i (z - t • v) := fun i => by
    rw [φs]
    by_cases q : 0 < φ i v
    · have := mn i (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)
      rw [← ht, le_div_iff₀ q] at this; linarith
    · rw [le_antisymm (not_lt.1 q) (φv i).1, mul_zero, sub_zero]; exact φz i
  have zr : φ i0 (z - t • v) = 0 := by rw [φs, ht, div_mul_cancel₀ _ p0.ne', sub_self]
  have : CQ F (z - t • v) := by
    generalize z - t • v = y at nn zr
    have e0 : ∀ k, 0 ≤ l k ⬝ᵥ y := fun k => by have := nn (.inl k); simp only [φ, ph, rr, zero_mul, sub_zero] at this; exact this
    have e1 : ∀ g, y 0 ≤ ph F l (.inr (.inr g)) ⬝ᵥ y := fun g => by have := nn (.inr (.inr g)); simp only [φ, rr, one_mul] at this; linarith
    have e2 : ∀ g, y 0 ≤ 4 * (al F l g ⬝ᵥ y + ar F l g ⬝ᵥ y) := fun g => by have := nn (.inr (.inl (vx g))); simp only [φ, rr, one_mul, ph_m, mm_al] at this; linarith
    rcases i0 with k | k | g
    · refine CQ_ed hn h k ?_ (e1 _) (e1 _)
      simp only [φ, ph, rr, zero_mul, sub_zero] at zr; exact zr
    · have q : 4 * (al F l (.r k) ⬝ᵥ y + ar F l (.r k) ⬝ᵥ y) = y 0 := by
        have : 4 * (mm F l (vx (.r k : DihedralGroup n)) ⬝ᵥ y) - 1 * y 0 = 0 := by rw [← ph_m]; exact zr
        rw [mm_al] at this; linarith
      have a := e1 (.r k); have b := e1 (fl (.r k))
      rw [ph_s] at a b; rw [(al_fl _).1, (al_fl _).2] at b
      have := CQ_md hn h (.r k) (z := y) (by linarith) (by linarith)
      rwa [q, sub_self, zero_smul, sub_zero] at this
    · have q : 8 / 3 * (al F l g ⬝ᵥ y) + 8 * (ar F l g ⬝ᵥ y) = y 0 := by
        have : ph F l (.inr (.inr g)) ⬝ᵥ y - 1 * y 0 = 0 := zr
        rw [ph_s] at this; linarith
      have := CQ_sd hn h g (z := y) (al_nn hn h g e0).2 (by linarith [e2 g])
      rwa [q, sub_self, zero_smul, sub_zero] at this
  have := this.add (CQ.one t0 (.r 0) true)
  rwa [sub_add_cancel] at this

/-- a part of height c in the polygon of the 4n points -/
theorem CQ_part {z : EV 3} {c : ℝ} (c0 : 0 < c) (c1 : c ≤ z 0) (hm : ∀ i, rr i * c ≤ ph F l i ⬝ᵥ z) : ∃ q, CQ F q ∧ q 0 = c ∧ ∀ k, 0 ≤ l k ⬝ᵥ (z - q) := by
  have hz : ∀ k, 0 ≤ l k ⬝ᵥ z := fun k => by have := hm (.inl k); simp only [ph, rr, zero_mul] at this; exact this
  by_cases k : ∀ i, rr i * z 0 ≤ ph F l i ⬝ᵥ z
  · have p : 0 < z 0 := by linarith
    refine ⟨(c / z 0) • z, (CQ_all hn h k).smul (div_pos c0 p).le, by rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ p.ne'], fun j => ?_⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have : c / z 0 ≤ 1 := (div_le_one p).2 c1
    nlinarith [hz j]
  · push Not at k
    obtain ⟨i, hi⟩ := k
    have hs : ∀ g, c ≤ 8 / 3 * (al F l g ⬝ᵥ z) + 8 * (ar F l g ⬝ᵥ z) := fun g => by have := hm (.inr (.inr g)); simp only [rr, one_mul, ph_s] at this; exact this
    have hd : ∀ g, c ≤ 4 * (al F l g ⬝ᵥ z + ar F l g ⬝ᵥ z) := fun g => by have := hm (.inr (.inl (vx g))); simp only [rr, one_mul, ph_m, mm_al] at this; exact this
    -- the flag at which a condition fails
    obtain ⟨g, hg⟩ : ∃ g, 8 / 3 * (al F l g ⬝ᵥ z) + 8 * (ar F l g ⬝ᵥ z) < z 0 ∨ 4 * (al F l g ⬝ᵥ z + ar F l g ⬝ᵥ z) < z 0 := by
      rcases i with j | j | g
      · simp only [ph, rr, zero_mul] at hi; exact absurd (hz j) (not_le.2 hi)
      · refine ⟨.r j, Or.inr ?_⟩
        have : 4 * (mm F l (vx (.r j : DihedralGroup n)) ⬝ᵥ z) < 1 * z 0 := by rw [← ph_m]; exact hi
        rw [mm_al] at this; linarith
      · refine ⟨g, Or.inl ?_⟩
        have : ph F l (.inr (.inr g)) ⬝ᵥ z < 1 * z 0 := hi
        rw [ph_s] at this; linarith
    obtain ⟨n1, n2⟩ := al_nn hn h g hz
    obtain ⟨g', m, cp, m1, m2⟩ : ∃ g' m, CQ F (z - (z 0 - m) • fh F (vx g')) ∧ c ≤ m ∧ m ≤ z 0 := by
      have s1 := hs g; have s2 := hs (fl g); have s3 := hd g
      rw [(al_fl g).1, (al_fl g).2] at s2
      by_cases q : 3 * (ar F l g ⬝ᵥ z) ≤ al F l g ⬝ᵥ z
      · exact ⟨g, _, CQ_sd hn h g n2 q, s1, by rcases hg with r | r <;> linarith⟩
      by_cases q' : 3 * (al F l g ⬝ᵥ z) ≤ ar F l g ⬝ᵥ z
      · refine ⟨fl g, _, CQ_sd hn h (fl g) (by rw [(al_fl g).2]; exact n1) (by rw [(al_fl g).1, (al_fl g).2]; exact q'), ?_, ?_⟩ <;> rw [(al_fl g).1, (al_fl g).2]
        · exact s2
        · rcases hg with r | r <;> linarith
      · push Not at q q'
        exact ⟨g, _, CQ_md hn h g q'.le q.le, s3, by rcases hg with r | r <;> linarith⟩
    have p : 0 < m := by linarith
    refine ⟨(c / m) • (z - (z 0 - m) • fh F (vx g')), cp.smul (div_pos c0 p).le, ?_, fun j => ?_⟩
    · have : fh F (vx g') 0 = 1 := rfl
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, this]; rw [show z 0 - (z 0 - m) * 1 = m by ring, div_mul_cancel₀ _ p.ne']
    · have t1 : c / m ≤ 1 := (div_le_one p).2 m1
      have t0 : 0 ≤ c / m := (div_pos c0 p).le
      have a1 := (h.nn j (vx g')).1
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have b1 := hz j
      have b2 : 0 ≤ (z 0 - m) * (l j ⬝ᵥ fh F (vx g')) := mul_nonneg (by linarith) a1
      nlinarith [mul_nonneg t0 b2, mul_nonneg (sub_nonneg.2 t1) b1]

end

end NamelessShapes.KeptExact

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptHub

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The polytope over one polygon in the space with the two further coordinates: vertices, facets and the table

=== HAND PROOF
See the head of `KeptHub.lean`. The cone: let `(u, a', b')` satisfy all conditions, `c = a' + b'`. If `c = 0`, then `u` is a sum of the `w_k`. If not, `CQ_part` gives `q`, a sum of the points of the plane with `q_0 = c`, such that `u - q` is a sum of the `w_k`; each point of `q` is divided between the two sides in the ratio `a' : b'`.
A vertex is the only common zero of the forms that vanish at it, by the frame of its flag; a form that vanishes at the vertices of a facet is a multiple of its form, because it is fixed by its values at three neighbours and by its last two entries.
The combinatorial part: each special vertex lies on four facets; `ZZ_edg` lists the edges between special vertices with the same type; the graph is connected.

=== FIDELITY
Steps and no printed statements. `ZZ` is the table of Lemma 8.18: special vertices are named by the flag, the side `±1` and the type (outer is `true`).
-/

open Module Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV Pol)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon)

/-! ## 1. Vectors with two further coordinates -/

def pk (u : EV 3) (a b : ℝ) : EV 5 := ![u 0, u 1, u 2, a, b]

theorem pk_dot (u u' : EV 3) (a b a' b' : ℝ) : pk u a b ⬝ᵥ pk u' a' b' = u ⬝ᵥ u' + a * a' + b * b' := by
  simp [pk, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]
theorem pk_ex (y : EV 5) : ∃ u a b, y = pk u a b := ⟨![y 0, y 1, y 2], y 3, y 4, by funext i; fin_cases i <;> rfl⟩
theorem pk_smul (c : ℝ) (u : EV 3) (a b : ℝ) : c • pk u a b = pk (c • u) (c * a) (c * b) := by funext i; fin_cases i <;> simp [pk]
theorem pk_0 (u : EV 3) (a b : ℝ) : pk u a b 0 = u 0 := rfl

noncomputable def sa (e : ℤˣ) : ℝ := if e = 1 then 1 else 0
noncomputable def sb (e : ℤˣ) : ℝ := if e = 1 then 0 else 1

theorem sab : sa 1 = 1 ∧ sb 1 = 0 ∧ sa (-1) = 0 ∧ sb (-1) = 1 := by
  have : (-1 : ℤˣ) ≠ 1 := by decide
  exact ⟨ite_eq_left rfl, ite_eq_left rfl, ite_eq_right this, ite_eq_right this⟩

theorem sum_units (f : ℤˣ → ℝ) : ∑ e, f e = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide)]

section
variable {n : ℕ} [NeZero n] {F : ZMod n → Fin 2 → ℝ} {l : ZMod n → EV 3}

/-- the names of the vertices -/
abbrev Vn (n : ℕ) := ZMod n ⊕ ((DihedralGroup n × ℤˣ) × Bool)
/-- the names of the facets -/
abbrev Fn (n : ℕ) := In n ⊕ Option ℤˣ

noncomputable def xx (F : ZMod n → Fin 2 → ℝ) : Vn n → EV 5
  | .inl k => pk (fh F k) 0 0
  | .inr v => pk (QQ F v.1.1 v.2) (sa v.1.2) (sb v.1.2)
noncomputable def hh (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) : Fn n → EV 5
  | .inl i => pk (ph F l i) (-rr i) (-rr i)
  | .inr (some e) => pk 0 (sb e) (sa e)
  | .inr none => pk (Pi.single 0 1) (-1) (-1)

theorem sg0 (u : EV 3) : (Pi.single 0 1 : EV 3) ⬝ᵥ u = u 0 := by simp

theorem xx_0 (v : Vn n) : xx F v 0 = 1 := by
  rcases v with k | v
  · rfl
  · exact QQ_0 _ _

theorem units_two (e : ℤˣ) : (e = 1 ∧ sa e = 1 ∧ sb e = 0) ∨ (e = -1 ∧ sa e = 0 ∧ sb e = 1) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  exacts [Or.inl ⟨rfl, sab.1, sab.2.1⟩, Or.inr ⟨rfl, sab.2.2.1, sab.2.2.2⟩]

theorem split (f : DihedralGroup n × Bool → ℝ) (H : ℤˣ → ℝ) : ∑ v : (DihedralGroup n × ℤˣ) × Bool, f (v.1.1, v.2) * H v.1.2 = (H 1 + H (-1)) * ∑ w, f w := by
  simp only [Fintype.sum_prod_type, sum_units, Fintype.sum_bool]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

variable (hn : 3 ≤ n)
include hn

/-- a vertex is fixed by its facets -/
theorem names_inj {u u' : Vn n} (H : ∀ f : Fn n, ZZ f u → ZZ f u') : u' = u := by
  have uu : (1 : ℤˣ) ≠ -1 := by decide
  rcases u with k | ⟨⟨g, e⟩, b⟩
  · have a1 := H (.inr (some 1)) trivial; have a2 := H (.inr (some (-1))) trivial
    rcases u' with j | v
    · exact congrArg _ (H (.inl (.inr (.inl k))) (show k = k from rfl))
    · exact absurd ((show v.1.2 = 1 from a1).symm.trans a2) uu
  · have a0 := H (.inr none) trivial
    rcases u' with j | ⟨⟨g', e'⟩, b'⟩
    · exact a0.elim
    · have a1 : e' = e := H (.inr (some e)) (show e = e from rfl)
      have a2 : g' = g := H (.inl (.inr (.inr g))) (show g = g from rfl)
      subst a1 a2
      cases b
      · have : b' = false ∧ vx g' = vx g' := H (.inl (.inr (.inl (vx g')))) ⟨rfl, rfl⟩
        rw [this.1]
      · have : b' = true ∧ ex g' = ex g' := H (.inl (.inl (ex g'))) ⟨rfl, rfl⟩
        rw [this.1]

/-- a facet is fixed by its vertices -/
theorem facets_inj {f f' : Fn n} (H : ∀ v : Vn n, ZZ f v → ZZ f' v) : f' = f := by
  have uu : ∀ e : ℤˣ, -e ≠ e := by decide
  have tr : ∀ k : ZMod n, k + 1 ≠ k := fun k => (third_name hn k).2.2
  rcases f with (k | k | g) | (_ | e) <;> rcases f' with (k' | k' | g') | (_ | e')
  -- an edge
  · have : true = true ∧ ex (.r k : DihedralGroup n) = k' := H (.inr ((.r k, 1), true)) ⟨rfl, rfl⟩
    exact congrArg _ (congrArg _ this.2.symm)
  · have : true = false ∧ _ := H (.inr ((.r k, 1), true)) ⟨rfl, rfl⟩
    exact absurd this.1 (by decide)
  · have a1 : k = vx g' := H (.inl k) (Or.inl rfl); have a2 : k + 1 = vx g' := H (.inl (k + 1)) (Or.inr rfl)
    exact absurd (a2.trans a1.symm) (tr k)
  · exact (H (.inl k) (Or.inl rfl)).elim
  · have : (-e') = e' := H (.inr ((.r k, -e'), true)) ⟨rfl, rfl⟩
    exact absurd this (uu _)
  -- a vertex
  · have : false = true ∧ _ := H (.inr ((.r k, 1), false)) ⟨rfl, rfl⟩
    exact absurd this.1 (by decide)
  · have : k = k' := H (.inl k) (show k = k from rfl)
    rw [this]
  · have a1 : (.r k : DihedralGroup n) = g' := H (.inr ((.r k, 1), false)) ⟨rfl, rfl⟩
    have a2 : (.sr (-k) : DihedralGroup n) = g' := H (.inr ((.sr (-k), 1), false)) ⟨rfl, neg_neg k⟩
    exact absurd (a1.trans a2.symm) (by intro q; cases q)
  · exact (H (.inl k) (show k = k from rfl)).elim
  · have : (-e') = e' := H (.inr ((.r k, -e'), false)) ⟨rfl, rfl⟩
    exact absurd this (uu _)
  -- a flag
  · have : false = true ∧ _ := H (.inr ((g, 1), false)) (show g = g from rfl)
    exact absurd this.1 (by decide)
  · have : true = false ∧ _ := H (.inr ((g, 1), true)) (show g = g from rfl)
    exact absurd this.1 (by decide)
  · have : g = g' := H (.inr ((g, 1), true)) (show g = g from rfl)
    rw [this]
  · exact (H (.inl (vx g)) (show vx g = vx g from rfl)).elim
  · have : (-e') = e' := H (.inr ((g, -e'), true)) (show g = g from rfl)
    exact absurd this (uu _)
  -- the top
  · have : false = true ∧ _ := H (.inr ((.r 0, 1), false)) trivial
    exact absurd this.1 (by decide)
  · have : true = false ∧ _ := H (.inr ((.r 0, 1), true)) trivial
    exact absurd this.1 (by decide)
  · have a1 : (.r 0 : DihedralGroup n) = g' := H (.inr ((.r 0, 1), true)) trivial
    have a2 : (.sr 0 : DihedralGroup n) = g' := H (.inr ((.sr 0, 1), true)) trivial
    exact absurd (a1.trans a2.symm) (by intro q; cases q)
  · rfl
  · have : (-e') = e' := H (.inr ((.r 0, -e'), true)) trivial
    exact absurd this (uu _)
  -- a side
  · have : false = true ∧ _ := H (.inr ((.r 0, e), false)) (show e = e from rfl)
    exact absurd this.1 (by decide)
  · have : true = false ∧ _ := H (.inr ((.r 0, e), true)) (show e = e from rfl)
    exact absurd this.1 (by decide)
  · have a1 : (.r 0 : DihedralGroup n) = g' := H (.inr ((.r 0, e), true)) (show e = e from rfl)
    have a2 : (.sr 0 : DihedralGroup n) = g' := H (.inr ((.sr 0, e), true)) (show e = e from rfl)
    exact absurd (a1.trans a2.symm) (by intro q; cases q)
  · exact (H (.inl 0) trivial).elim
  · have : e = e' := H (.inr ((.r 0, e), true)) (show e = e from rfl)
    rw [this]

/-! ## 2. The polytope -/

variable (h : PolyD F l)
include h

theorem hx (f : Fn n) (v : Vn n) : 0 ≤ hh F l f ⬝ᵥ xx F v ∧ (hh F l f ⬝ᵥ xx F v = 0 ↔ ZZ f v) := by
  rcases f with i | (_ | e) <;> rcases v with k | ⟨⟨g, e'⟩, b⟩
  · have := ph_fh hn h i k
    simp only [hh, xx, pk_dot, mul_zero, add_zero]; exact this
  · have := ph_QQ hn h i g e' b
    have e1 : hh F l (.inl i) ⬝ᵥ xx F (.inr ((g, e'), b)) = ph F l i ⬝ᵥ QQ F g b - rr i := by
      simp only [hh, xx, pk_dot]
      rcases units_two e' with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> ring
    rw [e1]; exact this
  · have e1 : hh F l (.inr none) ⬝ᵥ xx F (.inl k) = 1 := by simp only [hh, xx, pk_dot, sg0, mul_zero, add_zero]; rfl
    rw [e1]; exact ⟨zero_le_one, iff_of_false one_ne_zero id⟩
  · have e1 : hh F l (.inr none) ⬝ᵥ xx F (.inr ((g, e'), b)) = 0 := by
      simp only [hh, xx, pk_dot, sg0, QQ_0]
      rcases units_two e' with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> norm_num
    rw [e1]; exact ⟨le_rfl, iff_of_true rfl trivial⟩
  · have e1 : hh F l (.inr (some e)) ⬝ᵥ xx F (.inl k) = 0 := by simp only [hh, xx, pk_dot, zero_dotProduct, mul_zero, add_zero]
    rw [e1]; exact ⟨le_rfl, iff_of_true rfl trivial⟩
  · have e1 : hh F l (.inr (some e)) ⬝ᵥ xx F (.inr ((g, e'), b)) = sb e * sa e' + sa e * sb e' := by simp only [hh, xx, pk_dot, zero_dotProduct, zero_add]
    rw [e1]; show 0 ≤ _ ∧ (_ ↔ e' = e)
    rcases units_two e with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;> rcases units_two e' with ⟨rfl, a', b'⟩ | ⟨rfl, a', b'⟩ <;> (first | rw [a, b, a', b'] | rw [a, b]) <;> norm_num

/-- each facet has a special vertex -/
theorem has_sp (f : Fn n) : ∃ v, ZZ f (.inr v) := by
  rcases f with (k | k | g) | (_ | e)
  exacts [⟨((.r k, 1), true), rfl, rfl⟩, ⟨((.r k, 1), false), rfl, rfl⟩, ⟨((g, 1), true), rfl⟩, ⟨((1, 1), true), trivial⟩, ⟨((1, e), true), rfl⟩]

theorem hub_kv (v : Vn n) (y : EV 5) (H : ∀ f, ZZ f v → hh F l f ⬝ᵥ y = 0) : ∃ c : ℝ, y = c • xx F v := by
  obtain ⟨u, a, b, rfl⟩ := pk_ex y
  rcases v with k | ⟨⟨g, e⟩, t⟩
  · have h1 := H (.inr (some 1)) trivial; have h2 := H (.inr (some (-1))) trivial
    have h3 := H (.inl (.inl (k - 1))) (Or.inr (by ring)); have h4 := H (.inl (.inl k)) (Or.inl rfl)
    simp only [hh, pk_dot, zero_dotProduct, sab.1, sab.2.1, sab.2.2.1, sab.2.2.2, zero_mul, one_mul, zero_add, add_zero, ph, rr, neg_zero] at h1 h2 h3 h4
    obtain ⟨c, hc⟩ := h.kv hn k u h3 h4
    exact ⟨c, by rw [xx, pk_smul, h1, h2, hc, mul_zero]⟩
  · have h1 := H (.inr none) trivial; have h2 := H (.inr (some e)) rfl; have h3 := H (.inl (.inr (.inr g))) rfl
    simp only [hh, pk_dot, sg0, zero_dotProduct, zero_add] at h1 h2 h3
    rw [ph_s] at h3; simp only [rr] at h3
    have fr := frame hn h g u
    have ab : a = u 0 * sa e ∧ b = u 0 * sb e := by
      rcases units_two e with ⟨-, p, q⟩ | ⟨-, p, q⟩ <;> rw [p, q] at h2 ⊢ <;> constructor <;> linarith
    refine ⟨u 0, ?_⟩
    rw [xx, pk_smul, ← ab.1, ← ab.2]
    congr 1
    cases t
    · have h4 := H (.inl (.inr (.inl (vx g)))) ⟨rfl, rfl⟩
      simp only [hh, pk_dot] at h4
      rw [ph_m, mm_al] at h4; simp only [rr] at h4
      have e1 : ar F l g ⬝ᵥ u = u 0 / 16 := by linarith
      have e2 : al F l g ⬝ᵥ u = 3 / 16 * u 0 := by linarith
      rw [e1, e2] at fr
      generalize u 0 = s at *
      rw [fr]; simp only [QQ]; module
    · have h4 := H (.inl (.inl (ex g))) ⟨rfl, rfl⟩
      simp only [hh, pk_dot, ph, rr, neg_zero, zero_mul, add_zero] at h4
      have e1 : ar F l g ⬝ᵥ u = 0 := (ar_ex hn h g u).2 h4
      have e2 : al F l g ⬝ᵥ u = 3 / 8 * u 0 := by linarith
      rw [e1, e2] at fr
      generalize u 0 = s at *
      rw [fr]; simp only [QQ]; module

theorem hub_kf (f : Fn n) (y : EV 5) (H : ∀ v, ZZ f v → y ⬝ᵥ xx F v = 0) : ∃ c : ℝ, y = c • hh F l f := by
  obtain ⟨u, a, b, rfl⟩ := pk_ex y
  have Hs : ∀ g e t, ZZ f (.inr ((g, e), t)) → u ⬝ᵥ QQ F g t + a * sa e + b * sb e = 0 := fun g e t q => by
    have := H _ q; simpa only [xx, pk_dot] using this
  have H1 : ∀ g t, ZZ f (.inr ((g, 1), t)) → u ⬝ᵥ QQ F g t + a = 0 := fun g t q => by
    have := Hs g 1 t q; rw [sab.1, sab.2.1] at this; linarith
  have H2 : ∀ g t, ZZ f (.inr ((g, -1), t)) → u ⬝ᵥ QQ F g t + b = 0 := fun g t q => by
    have := Hs g (-1) t q; rw [sab.2.2.1, sab.2.2.2] at this; linarith
  have H0 : ∀ k, ZZ f (.inl k) → u ⬝ᵥ fh F k = 0 := fun k q => by
    have := H _ q; simpa only [xx, pk_dot, mul_zero, add_zero] using this
  rcases f with (k | k | g) | (_ | e)
  · have a1 := H0 k (Or.inl rfl); have a2 := H0 (k + 1) (Or.inr rfl)
    have a3 := H1 (.r k) true ⟨rfl, rfl⟩; have a4 := H2 (.r k) true ⟨rfl, rfl⟩
    have a1' : u ⬝ᵥ fh F (vx (.r k : DihedralGroup n)) = 0 := a1
    have a2' : u ⬝ᵥ fh F (ot (.r k : DihedralGroup n)) = 0 := a2
    rw [QQ_t, a1', a2'] at a3 a4
    have p := (nb_pos hn h k).2
    refine ⟨(l k ⬝ᵥ fh F (k - 1))⁻¹ * (u ⬝ᵥ fh F (k - 1)), ?_⟩
    rw [hh, pk_smul]
    have e1 : u = ((l k ⬝ᵥ fh F (k - 1))⁻¹ * (u ⬝ᵥ fh F (k - 1))) • l k := by
      refine vec_eq hn h (.r k) ?_ ?_ ?_
      · show u ⬝ᵥ fh F k = _ ⬝ᵥ fh F k; rw [a1, smul_dotProduct, (l_zero hn h k).1, smul_zero]
      · show u ⬝ᵥ fh F (k + 1) = _ ⬝ᵥ fh F (k + 1); rw [a2, smul_dotProduct, (l_zero hn h k).2.1, smul_zero]
      · show u ⬝ᵥ fh F (k - 1) = _ ⬝ᵥ fh F (k - 1); rw [smul_dotProduct, smul_eq_mul]; field_simp
    have e2 : a = 0 := by linarith
    have e3 : b = 0 := by linarith
    simp only [ph, rr, neg_zero, mul_zero]
    rw [← e1, e2, e3]
  · have a1 : u ⬝ᵥ fh F (vx (.r k : DihedralGroup n)) = 0 := H0 k rfl
    have a3 := H1 (.r k) false ⟨rfl, rfl⟩; have a4 := H2 (.r k) false ⟨rfl, rfl⟩
    obtain ⟨f1, f2, f3⟩ := fl_vals (.r k : DihedralGroup n)
    have a5 := H1 (fl (.r k)) false ⟨rfl, f1⟩
    rw [QQ_f, a1] at a3 a4; rw [QQ_f, f1, f2, f3, a1] at a5
    have B : u ⬝ᵥ fh F (ot (.r k : DihedralGroup n)) = -4 * a := by linarith
    have C : u ⬝ᵥ fh F (oq (.r k : DihedralGroup n)) = -4 * a := by linarith
    refine ⟨-a, ?_⟩
    rw [hh, pk_smul]
    have e1 : u = (-a) • ph F l (.inr (.inl k)) := by
      refine vec_eq hn h (.r k) ?_ ?_ ?_
      · rw [a1, smul_dotProduct, ph_m]; show 0 = (-a) • (4 * (mm F l k ⬝ᵥ fh F k)); rw [mm_self hn h, mul_zero, smul_zero]
      · rw [B, smul_dotProduct, ph_m]; show _ = (-a) • (4 * (mm F l k ⬝ᵥ fh F (k + 1))); rw [mm_succ hn h, smul_eq_mul]; ring
      · rw [C, smul_dotProduct, ph_m]; show _ = (-a) • (4 * (mm F l k ⬝ᵥ fh F (k - 1))); rw [mm_pred hn h, smul_eq_mul]; ring
    have e3 : b = a := by linarith
    simp only [rr]
    rw [← e1, e3]; congr 1 <;> ring
  · have a1 := H0 (vx g) rfl
    have a3 := H1 g true rfl; have a4 := H2 g true rfl; have a5 := H1 g false rfl
    rw [QQ_t, a1] at a3 a4; rw [QQ_f, a1] at a5
    have B : u ⬝ᵥ fh F (ot g) = -(8 / 3) * a := by linarith
    have C : u ⬝ᵥ fh F (oq g) = -8 * a := by linarith
    obtain ⟨⟨c1, c2, c3⟩, c4, c5, c6⟩ := fac hn h g
    refine ⟨-a, ?_⟩
    rw [hh, pk_smul]
    have e1 : u = (-a) • ph F l (.inr (.inr g)) := by
      refine vec_eq hn h g ?_ ?_ ?_
      · rw [a1, smul_dotProduct, ph_s, c1, c4, smul_eq_mul]; ring
      · rw [B, smul_dotProduct, ph_s, c2, c5, smul_eq_mul]; ring
      · rw [C, smul_dotProduct, ph_s, c3, c6, smul_eq_mul]; ring
    have e3 : b = a := by linarith
    simp only [rr]
    rw [← e1, e3]; congr 1 <;> ring
  · have key : ∀ k, u ⬝ᵥ fh F k = -a := fun k => by
      have a3 := H1 (.r k) true trivial; have a4 := H1 (.sr (-k - 1)) true trivial
      have v1 : vx (.sr (-k - 1) : DihedralGroup n) = k + 1 := by show -(-k - 1) = k + 1; ring
      have v2 : ot (.sr (-k - 1) : DihedralGroup n) = k := by show -(-k - 1) - 1 = k; ring
      rw [QQ_t] at a3 a4; rw [v1, v2] at a4
      have a3 : 5 / 8 * (u ⬝ᵥ fh F k) + 3 / 8 * (u ⬝ᵥ fh F (k + 1)) + a = 0 := a3
      linarith
    have a5 := H1 (.r 0) true trivial; have a6 := H2 (.r 0) true trivial
    have e1 : u = (-a) • (Pi.single 0 1 : EV 3) := by
      have s : ∀ k, ((-a) • (Pi.single 0 1 : EV 3)) ⬝ᵥ fh F k = -a := fun k => by rw [smul_dotProduct, sg0]; show (-a) • (1 : ℝ) = -a; simp
      exact vec_eq hn h (.r 0) (by rw [key, s]) (by rw [key, s]) (by rw [key, s])
    refine ⟨-a, ?_⟩
    have e3 : b = a := by linarith
    rw [hh, pk_smul, ← e1, e3]; congr 1 <;> ring
  · have key : ∀ k, u ⬝ᵥ fh F k = 0 := fun k => H0 k trivial
    have e1 : u = 0 := vec_eq hn h (.r 0) (by rw [key, zero_dotProduct]) (by rw [key, zero_dotProduct]) (by rw [key, zero_dotProduct])
    have a3 := Hs 1 e true rfl
    rw [e1, zero_dotProduct, zero_add] at a3
    refine ⟨a * sb e + b * sa e, ?_⟩
    rw [hh, pk_smul, smul_zero, e1]
    rcases units_two e with ⟨-, p, q⟩ | ⟨-, p, q⟩ <;> rw [p, q] at a3 ⊢ <;> congr 1 <;> linarith

theorem hub_comp (y : EV 5) (H : ∀ f, 0 ≤ hh F l f ⬝ᵥ y) : ∃ c : Vn n → ℝ, (∀ v, 0 ≤ c v) ∧ y = ∑ v, c v • xx F v := by
  obtain ⟨u, a, b, rfl⟩ := pk_ex y
  have b0 : 0 ≤ b := by have := H (.inr (some 1)); simp only [hh, pk_dot, zero_dotProduct, sab.1, sab.2.1] at this; linarith
  have a0 : 0 ≤ a := by have := H (.inr (some (-1))); simp only [hh, pk_dot, zero_dotProduct, sab.2.2.1, sab.2.2.2] at this; linarith
  have t0 : a + b ≤ u 0 := by have := H (.inr none); simp only [hh, pk_dot, sg0] at this; linarith
  have Hi : ∀ i, rr i * (a + b) ≤ ph F l i ⬝ᵥ u := fun i => by have := H (.inl i); simp only [hh, pk_dot] at this; linarith
  by_cases q : a + b = 0
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    obtain ⟨c, c0, hc⟩ := h.comp hn u fun k => by have := Hi (.inl k); simpa only [rr, zero_mul, ph] using this
    refine ⟨Sum.elim c 0, fun v => by rcases v with v | v; exacts [c0 v, le_rfl], ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, xx, pk_smul, mul_zero]
    rw [ea, eb, hc]
    funext i
    rw [Finset.sum_apply]
    fin_cases i <;> simp [pk, Finset.sum_apply]
  · have p : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm q)
    obtain ⟨w, ⟨r, r0, hw⟩, w0, hd⟩ := CQ_part hn h p t0 Hi
    obtain ⟨c, c0, hc⟩ := h.comp hn (u - w) hd
    have tot : ∑ w, r w = a + b := by
      rw [← w0, hw, Finset.sum_apply]; exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, QQ_0, smul_eq_mul, mul_one]
    let H' : ℤˣ → ℝ := fun e => (a * sa e + b * sb e) / (a + b)
    have H1 : H' 1 = a / (a + b) := by simp only [H', sab.1, sab.2.1, mul_one, mul_zero, add_zero]
    have H2 : H' (-1) = b / (a + b) := by simp only [H', sab.2.2.1, sab.2.2.2, mul_one, mul_zero, zero_add]
    have H0 : ∀ e, 0 ≤ H' e := fun e => by rcases units_two e with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [by rw [H1]; positivity, by rw [H2]; positivity]
    refine ⟨Sum.elim c fun v => r (v.1.1, v.2) * H' v.1.2, fun v => by rcases v with v | v; exacts [c0 v, mul_nonneg (r0 _) (H0 _)], ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, xx, pk_smul, mul_zero]
    have eu : ∀ j, u j = ∑ k, c k * fh F k j + ∑ v : (DihedralGroup n × ℤˣ) × Bool, r (v.1.1, v.2) * H' v.1.2 * QQ F v.1.1 v.2 j := fun j => by
      have e1 : u j = (u - w) j + w j := by rw [Pi.sub_apply]; ring
      rw [e1, hc, hw, Finset.sum_apply, Finset.sum_apply]
      congr 1
      have := split (n := n) (fun x => r x * QQ F x.1 x.2 j) H'
      rw [H1, H2, ← add_div, div_self q, one_mul] at this
      refine Eq.trans ?_ (this.symm.trans (Finset.sum_congr rfl fun v _ => by ring))
      exact Finset.sum_congr rfl fun x _ => rfl
    have ea : a = ∑ v : (DihedralGroup n × ℤˣ) × Bool, r (v.1.1, v.2) * H' v.1.2 * sa v.1.2 := by
      have := split (n := n) r fun e => H' e * sa e
      rw [sab.1, sab.2.2.1, H1, tot] at this
      rw [Finset.sum_congr rfl fun v _ => mul_assoc _ _ _, this]; field_simp; ring
    have eb : b = ∑ v : (DihedralGroup n × ℤˣ) × Bool, r (v.1.1, v.2) * H' v.1.2 * sb v.1.2 := by
      have := split (n := n) r fun e => H' e * sb e
      rw [sab.2.1, sab.2.2.2, H2, tot] at this
      rw [Finset.sum_congr rfl fun v _ => mul_assoc _ _ _, this]; field_simp; ring
    funext i
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    fin_cases i
    · exact eu 0
    · exact eu 1
    · exact eu 2
    · show a = ∑ k : ZMod n, (0 : ℝ) + _; rw [Finset.sum_const_zero, zero_add]; exact ea
    · show b = ∑ k : ZMod n, (0 : ℝ) + _; rw [Finset.sum_const_zero, zero_add]; exact eb

/-- **THE POLYTOPE** -/
theorem hub_pol : Pol (xx F) (hh F l) where
  nn f v := (hx hn h f v).1
  pos := ⟨Pi.single 0 1, fun v => by
    have : (Pi.single 0 1 : EV 5) ⬝ᵥ xx F v = xx F v 0 := by simp
    rw [this, xx_0]; exact one_pos⟩
  nz f := by
    by_contra hc
    push Not at hc
    have all : ∀ v, ZZ f v := fun v => (hx hn h f v).2.1 (le_antisymm (hc v) (hx hn h f v).1)
    have e1 := facets_inj hn (f := f) (f' := .inr none) fun v _ => (all v)|> fun _ => by
      by_contra q
      have := facets_inj hn (f := .inr none) (f' := f) fun v _ => all v
      subst this; exact q (all v)
    subst e1; exact all (.inl 0)
  kv v y H := hub_kv hn h v y fun f q => H f ((hx hn h f v).2.2 q)
  kf f y H := hub_kf hn h f y fun v q => H v ((hx hn h f v).2.2 q)
  iv v v' c e := names_inj hn fun f q => (hx hn h f v').2.1 (by rw [e, dotProduct_smul, (hx hn h f v).2.2 q, smul_zero])
  jf f f' c e := facets_inj hn fun v q => (hx hn h f' v).2.1 (by rw [e, smul_dotProduct, (hx hn h f v).2.2 q, smul_zero])
  comp y H := hub_comp hn h y H

end

/-! ## 3. The edges between special vertices -/

section
variable {n : ℕ} [NeZero n]

/-- four facets at each special vertex -/
theorem four (v : (DihedralGroup n × ℤˣ) × Bool) : Nat.card {f : Fn n // ZZ f (.inr v)} = 4 := by
  obtain ⟨⟨g, e⟩, b⟩ := v
  let c : Fin 4 → Fn n := ![.inl (match b with | true => .inl (ex g) | false => .inr (.inl (vx g))), .inl (.inr (.inr g)), .inr (some e), .inr none]
  have hc : ∀ f : Fn n, ZZ f (.inr ((g, e), b)) ↔ ∃ m, c m = f := fun f => by
    constructor
    · intro q
      rcases f with (k | k | g') | (_ | e')
      · obtain ⟨q1, q2⟩ : b = true ∧ ex g = k := q
        subst q1 q2; exact ⟨0, rfl⟩
      · obtain ⟨q1, q2⟩ : b = false ∧ vx g = k := q
        subst q1 q2; exact ⟨0, rfl⟩
      · have q : g = g' := q
        subst q; exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · have q : e = e' := q
        subst q; exact ⟨2, rfl⟩
    · rintro ⟨m, rfl⟩
      fin_cases m
      · cases b <;> exact ⟨rfl, rfl⟩
      · exact (rfl : g = g)
      · exact (rfl : e = e)
      · exact trivial
  have ci : Function.Injective c := fun i j q => by
    cases b <;> fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; cases q)
  have E : Fin 4 ≃ {f : Fn n // ZZ f (.inr ((g, e), b))} := Equiv.ofBijective (fun m => ⟨c m, (hc _).2 ⟨m, rfl⟩⟩)
    ⟨fun i j q => ci (congrArg Subtype.val q), fun f => by obtain ⟨m, hm⟩ := (hc f.1).1 f.2; exact ⟨m, Subtype.ext hm⟩⟩
  rw [← Nat.card_congr E, Nat.card_fin]

theorem edg_symm {A G Φ : Type} {Z : Φ → A ⊕ G → Prop} {g g' : G} (h : PT4.Jc.Edg Z g g') : PT4.Jc.Edg Z g' g := ⟨h.1.symm, fun u hu => (h.2 u fun f a b => hu f b a).symm⟩

/-- the four kinds of edges -/
theorem edge_type (g : DihedralGroup n) (e : ℤˣ) : PT4.Jc.Edg (ZZ (n := n)) ((g, e), true) ((g, e), false) := by
  refine ⟨by simp, fun u hu => ?_⟩
  have a1 := hu (.inr none) trivial trivial
  rcases u with j | ⟨⟨g', e'⟩, b'⟩
  · exact a1.elim
  · have a2 : g' = g := hu (.inl (.inr (.inr g))) rfl rfl
    have a3 : e' = e := hu (.inr (some e)) rfl rfl
    subst a2 a3; cases b'; exacts [Or.inr rfl, Or.inl rfl]
theorem edge_side (g : DihedralGroup n) (b : Bool) : PT4.Jc.Edg (ZZ (n := n)) ((g, 1), b) ((g, -1), b) := by
  refine ⟨by simp, fun u hu => ?_⟩
  have a1 := hu (.inr none) trivial trivial
  rcases u with j | ⟨⟨g', e'⟩, b'⟩
  · exact a1.elim
  · have a2 : g' = g := hu (.inl (.inr (.inr g))) rfl rfl
    subst a2
    have a3 : b' = b := by
      cases b
      · exact (show b' = false ∧ _ from hu (.inl (.inr (.inl (vx g')))) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1
      · exact (show b' = true ∧ _ from hu (.inl (.inl (ex g'))) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1
    subst a3
    rcases Int.units_eq_one_or e' with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
theorem edge_fl (g : DihedralGroup n) (e : ℤˣ) : PT4.Jc.Edg (ZZ (n := n)) ((g, e), false) ((fl g, e), false) := by
  refine ⟨fun q => ?_, fun u hu => ?_⟩
  · have := congrArg (fun v => v.1.1) q; rcases g with i | i <;> cases this
  have a1 := hu (.inr none) trivial trivial
  rcases u with j | ⟨⟨g', e'⟩, b'⟩
  · exact a1.elim
  · have a3 : e' = e := hu (.inr (some e)) rfl rfl
    obtain ⟨a4, a5⟩ : b' = false ∧ vx g' = vx g := hu (.inl (.inr (.inl (vx g)))) ⟨rfl, rfl⟩ ⟨rfl, (fl_vals g).1⟩
    subst a3 a4
    rcases vx_eq a5.symm with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
theorem edge_fe (g : DihedralGroup n) (e : ℤˣ) : PT4.Jc.Edg (ZZ (n := n)) ((g, e), true) ((fe g, e), true) := by
  have fx : ex (fe g) = ex g := by
    rcases g with i | i
    · show -(-i - 1) - 1 = i; ring
    · rfl
  refine ⟨fun q => ?_, fun u hu => ?_⟩
  · have := congrArg (fun v => v.1.1) q; rcases g with i | i <;> cases this
  have a1 := hu (.inr none) trivial trivial
  rcases u with j | ⟨⟨g', e'⟩, b'⟩
  · exact a1.elim
  · have a3 : e' = e := hu (.inr (some e)) rfl rfl
    obtain ⟨a4, a5⟩ : b' = true ∧ ex g' = ex g := hu (.inl (.inl (ex g))) ⟨rfl, rfl⟩ ⟨rfl, fx⟩
    subst a3 a4
    rcases ex_eq a5.symm with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

/-- the graph is connected -/
theorem conn (v w : (DihedralGroup n × ℤˣ) × Bool) : Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) v w := by
  have sy : ∀ {v w}, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) v w → Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) w v := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (edg_symm h)).trans ih
  have b0 : ∀ g e b, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) ((g, e), false) ((g, e), b) := fun g e b => by
    cases b; exacts [.refl, .single (edg_symm (edge_type g e))]
  have e0 : ∀ g e, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) ((g, 1), false) ((g, e), false) := fun g e => by
    rcases Int.units_eq_one_or e with rfl | rfl; exacts [.refl, .single (edge_side g false)]
  have f0 : ∀ g, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) ((g, 1), false) ((fl g, 1), false) := fun g => .single (edge_fl g 1)
  have st : ∀ k : ZMod n, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) ((.r k, 1), false) ((.r (k + 1), 1), false) := fun k => by
    have a1 := (b0 (.r k) 1 true).tail (edge_fe (.r k) 1)
    have a2 := (a1.trans (sy (b0 _ 1 true))).trans (f0 _)
    have e : fl (fe (.r k : DihedralGroup n)) = .r (k + 1) := by show DihedralGroup.r (-(-k - 1)) = _; congr 1; ring
    rwa [e] at a2
  have r0 : ∀ k : ℕ, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) ((.r 0, 1), false) ((.r (k : ZMod n), 1), false) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact ih.trans (st _)
  have all : ∀ v, Relation.ReflTransGen (PT4.Jc.Edg (ZZ (n := n))) ((.r 0, 1), false) v := by
    rintro ⟨⟨g, e⟩, b⟩
    refine (Relation.ReflTransGen.trans ?_ (e0 g e)).trans (b0 g e b)
    rcases g with i | i
    · have := r0 i.val; rwa [ZMod.natCast_zmod_val] at this
    · have := (r0 (-i).val).trans (f0 _); rw [ZMod.natCast_zmod_val] at this
      have e : fl (.r (-i) : DihedralGroup n) = .sr i := by show DihedralGroup.sr (- -i) = _; rw [neg_neg]
      rwa [e] at this
  exact (sy (all v)).trans (all w)

/-- an edge between vertices of one type: the flag stays, or the side stays and the flags have one vertex or one edge -/
theorem edg_same {g g' : DihedralGroup n} {e e' : ℤˣ} {b : Bool} (h : PT4.Jc.Edg (ZZ (n := n)) ((g, e), b) ((g', e'), b)) : (g' = g ∧ e' = -e) ∨ (e' = e ∧ (g' = fl g ∨ g' = fe g)) := by
  have uu : ∀ e e' : ℤˣ, e' ≠ e → e' = -e := by decide
  by_cases q : e' = e
  · subst q
    refine Or.inr ⟨rfl, ?_⟩
    have ng : g' ≠ g := fun r => h.1 (by rw [r])
    by_contra hc
    push Not at hc
    have := h.2 (.inr ((g, e'), !b)) fun f a b' => by
      rcases f with (k | k | g1) | (_ | e1)
      · obtain ⟨-, r⟩ : b = true ∧ ex g = k := a
        obtain ⟨-, r'⟩ : b = true ∧ ex g' = k := b'
        rcases ex_eq (r.trans r'.symm) with s | s
        exacts [absurd s ng, absurd s hc.2]
      · obtain ⟨-, r⟩ : b = false ∧ vx g = k := a
        obtain ⟨-, r'⟩ : b = false ∧ vx g' = k := b'
        rcases vx_eq (r.trans r'.symm) with s | s
        exacts [absurd s ng, absurd s hc.1]
      · exact absurd ((show g' = g1 from b').trans (show g = g1 from a).symm) ng
      · trivial
      · exact a
    rcases this with s | s <;> cases b <;> simp at s
  · refine Or.inl ⟨?_, uu _ _ q⟩
    by_contra ng
    have := h.2 (.inr ((g, e'), b)) fun f a b' => by
      rcases f with (k | k | g1) | (_ | e1)
      · exact a
      · exact a
      · exact a
      · trivial
      · exact b'
    rcases this with s | s
    · simp at s; exact q s
    · simp at s; exact ng s.symm

end

end NamelessShapes.KeptExact

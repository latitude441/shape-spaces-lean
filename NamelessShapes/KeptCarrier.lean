/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptTable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The group on the polytope over one polygon, and the carrier

=== HAND PROOF
A symmetry `d` of the names of the `n`-gon acts on the plane by the isometry `t(d)` with `t(d) u_k = u_(d k)`, `u_k = (cos 2πk/n, sin 2πk/n)`; a sign `-1` exchanges the last two coordinates. Together these are orthogonal `4 × 4` matrices, and `(d, ε) ↦` matrix is a homomorphism.
If `F_(d k)(gy) = t(d) F_k(y)`, then the vertices of the polytope over `F(y)` go to those over `F(gy)`, with the names moved as `(flag, side, type) ↦ (d · flag, ε · side, type)`. The table is kept. A group that is embedded in `Dih(n) × {1, -1}` by `g ↦ (θ(g), χ(g))` acts freely on the special vertices, so their names are pairs of an element of `G` and an orbit.
An element that takes one end of an edge to the other end keeps the type. By `edg_same` the flag stays and the side changes, so `θ(g) = 1` and `χ(g) = -1`; or the side stays and the two flags have a common vertex or a common edge, so `θ(g)` is a reflection of the names and `χ(g) = 1`. In both cases the matrix is a reflection (`refl_iff`), the square of `g` is `1`, and the facets at the edge are kept.
The theorem `carrier_of` of the library turns this table into the properties of a carrier.

=== FIDELITY
`kept_carrier` is Lemma 8.18 of the text, for any family `F(y)` of convex polygons with regular coordinates that satisfies the equation of Lemma 8.17. The vertices `e_k` are outside `V0`, `A` and `B` are the two facets. (G4) comes in `carrier_of` from the fact that the special vertices have two types.
-/

open Module Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV Pol)
open PT4.Syd (Ed pE IsMirror sh TA)
open PT4.Gf (av GAct)
open PL.N1 (GCarrier carrier_of pt avH facet_iff)
open PL.N2 (isoM IsRefl NoFix)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon)
open scoped InnerProductSpace

/-! ## 1. The points of the regular polygon -/

section
variable {n : ℕ} [NeZero n]

noncomputable def cu (k : ZMod n) : ℝ := (ZMod.toCircle k : ℂ).re
noncomputable def su (k : ZMod n) : ℝ := (ZMod.toCircle k : ℂ).im

theorem cu_add (j k : ZMod n) : cu (j + k) = cu j * cu k - su j * su k := by
  unfold cu su; rw [AddChar.map_add_eq_mul, Circle.coe_mul, Complex.mul_re]
theorem su_add (j k : ZMod n) : su (j + k) = cu j * su k + su j * cu k := by
  unfold cu su; rw [AddChar.map_add_eq_mul, Circle.coe_mul, Complex.mul_im]
theorem cu_neg (k : ZMod n) : cu (-k) = cu k := by
  unfold cu; rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_re]
theorem su_neg (k : ZMod n) : su (-k) = -su k := by
  unfold su; rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_im]
theorem cs_sq (k : ZMod n) : cu k * cu k + su k * su k = 1 := by
  have := Circle.normSq_coe (ZMod.toCircle k); rw [Complex.normSq_apply] at this; exact this
theorem cu_zero : cu (0 : ZMod n) = 1 := by unfold cu; rw [AddChar.map_zero_eq_one]; simp
theorem su_zero : su (0 : ZMod n) = 0 := by unfold su; rw [AddChar.map_zero_eq_one]; simp
theorem cs_inj {k : ZMod n} (h1 : cu k = 1) (h2 : su k = 0) : k = 0 := by
  refine ZMod.injective_toCircle (N := n) (Circle.ext (Complex.ext ?_ ?_))
  · exact h1.trans cu_zero.symm
  · exact h2.trans su_zero.symm

/-! ## 2. The matrices -/

def BM (a b c d p q : ℝ) : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ := (!![a, b, 0, 0; c, d, 0, 0; 0, 0, p, q; 0, 0, q, p] : Matrix (Fin 4) (Fin 4) ℝ)

theorem BM_mul (a b c d p q a' b' c' d' p' q' : ℝ) : BM a b c d p q * BM a' b' c' d' p' q' = BM (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') (p * p' + q * q') (p * q' + q * p') := by
  ext i j
  rw [Matrix.mul_apply]
  refine (Fin.sum_univ_four (f := fun k : Fin 4 => BM a b c d p q i k * BM a' b' c' d' p' q' k j)).trans ?_
  fin_cases i <;> fin_cases j <;> simp [BM] <;> ring
theorem BM_tr (a b c d p q : ℝ) : (BM a b c d p q)ᵀ = BM a c b d p q := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem BM_one : BM 1 0 0 1 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [BM]
theorem BM_vec (a b c d p q x0 x1 x2 x3 : ℝ) : BM a b c d p q *ᵥ (![x0, x1, x2, x3] : Fin 4 → ℝ) = (![a * x0 + b * x1, c * x0 + d * x1, p * x2 + q * x3, q * x2 + p * x3] : Fin 4 → ℝ) := by
  funext i
  refine (Fin.sum_univ_four (f := fun k : Fin 4 => BM a b c d p q i k * (![x0, x1, x2, x3] : Fin 4 → ℝ) k)).trans ?_
  fin_cases i <;> simp [BM]

theorem sab_mul (e e' : ℤˣ) : sa (e * e') = sa e * sa e' + sb e * sb e' ∧ sb (e * e') = sa e * sb e' + sb e * sa e' := by
  have m1 : (1 : ℤˣ) * -1 = -1 := by decide
  have m2 : (-1 : ℤˣ) * 1 = -1 := by decide
  have m3 : (-1 : ℤˣ) * -1 = 1 := by decide
  obtain ⟨a, b, c, d⟩ := sab
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;> simp only [m1, m2, m3, one_mul, mul_one, a, b, c, d] <;> norm_num

noncomputable def tt : DihedralGroup n × ℤˣ → Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ
  | (.r i, e) => BM (cu i) (-su i) (su i) (cu i) (sa e) (sb e)
  | (.sr i, e) => BM (cu i) (-su i) (-su i) (-cu i) (sa e) (sb e)

theorem tt_mul (w w' : DihedralGroup n × ℤˣ) : tt (w * w') = tt w * tt w' := by
  obtain ⟨d, e⟩ := w; obtain ⟨d', e'⟩ := w'
  obtain ⟨a1, a2⟩ := sab_mul e e'
  rcases d with i | i <;> rcases d' with j | j
  · show BM (cu (i + j)) (-su (i + j)) (su (i + j)) (cu (i + j)) (sa (e * e')) (sb (e * e')) = BM _ _ _ _ _ _ * BM _ _ _ _ _ _
    rw [BM_mul, a1, a2, cu_add, su_add]; congr 1 <;> ring
  · show BM (cu (j - i)) (-su (j - i)) (-su (j - i)) (-cu (j - i)) (sa (e * e')) (sb (e * e')) = BM _ _ _ _ _ _ * BM _ _ _ _ _ _
    rw [BM_mul, a1, a2, sub_eq_add_neg, cu_add, su_add, cu_neg, su_neg]; congr 1 <;> ring
  · show BM (cu (i + j)) (-su (i + j)) (-su (i + j)) (-cu (i + j)) (sa (e * e')) (sb (e * e')) = BM _ _ _ _ _ _ * BM _ _ _ _ _ _
    rw [BM_mul, a1, a2, cu_add, su_add]; congr 1 <;> ring
  · show BM (cu (j - i)) (-su (j - i)) (su (j - i)) (cu (j - i)) (sa (e * e')) (sb (e * e')) = BM _ _ _ _ _ _ * BM _ _ _ _ _ _
    rw [BM_mul, a1, a2, sub_eq_add_neg, cu_add, su_add, cu_neg, su_neg]; congr 1 <;> ring

theorem tt_one : tt (1 : DihedralGroup n × ℤˣ) = 1 := by
  show BM (cu (0 : ZMod n)) (-su (0 : ZMod n)) (su (0 : ZMod n)) (cu (0 : ZMod n)) (sa 1) (sb 1) = 1
  rw [cu_zero, su_zero, sab.1, sab.2.1, neg_zero, BM_one]

theorem tt_orth (w : DihedralGroup n × ℤˣ) : tt w ∈ Matrix.orthogonalGroup (Fin (3 + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  obtain ⟨d, e⟩ := w
  have E : sa e * sa e + sb e * sb e = 1 ∧ sa e * sb e + sb e * sa e = 0 := by rcases units_two e with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> norm_num
  rcases d with i | i
  · have c := cs_sq i
    show BM _ _ _ _ _ _ * (BM _ _ _ _ _ _)ᵀ = 1
    rw [BM_tr, BM_mul, E.1, E.2, ← BM_one]; congr 1 <;> first | ring1 | linear_combination c
  · have c := cs_sq i
    show BM _ _ _ _ _ _ * (BM _ _ _ _ _ _)ᵀ = 1
    rw [BM_tr, BM_mul, E.1, E.2, ← BM_one]; congr 1 <;> first | ring1 | linear_combination c

/-- the group `Dih(n) × {1, -1}` as orthogonal matrices -/
noncomputable def rho : DihedralGroup n × ℤˣ →* Matrix.orthogonalGroup (Fin (3 + 1)) ℝ where
  toFun w := ⟨tt w, tt_orth w⟩
  map_one' := Subtype.ext tt_one
  map_mul' w w' := Subtype.ext (tt_mul w w')

/-- which elements are reflections -/
def Mir (w : DihedralGroup n × ℤˣ) : Prop := (w.1 = 1 ∧ w.2 = -1) ∨ (w.2 = 1 ∧ ∃ i, w.1 = .sr i)

theorem dot4 (u x : Fin (3 + 1) → ℝ) : u ⬝ᵥ x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 := Fin.sum_univ_four (f := fun k : Fin 4 => u k * x k)

theorem four_ex (x : Fin (3 + 1) → ℝ) : x = (![x 0, x 1, x 2, x 3] : Fin 4 → ℝ) := by funext i; fin_cases i <;> rfl

theorem refl_of_mir {w : DihedralGroup n × ℤˣ} (h : Mir w) : IsRefl (tt w) := by
  obtain ⟨d, e⟩ := w
  rcases h with ⟨h1, h2⟩ | ⟨h2, i, h1⟩
  · obtain rfl : d = 1 := h1
    obtain rfl : e = -1 := h2
    refine ⟨(![0, 0, 1, -1] : Fin 4 → ℝ), fun q => ?_, fun x => ?_⟩
    · have := congrFun q (2 : Fin 4); simp at this
    · have e1 : tt ((1 : DihedralGroup n), (-1 : ℤˣ)) = BM 1 0 0 1 0 1 := by
        show BM (cu (0 : ZMod n)) (-su (0 : ZMod n)) (su (0 : ZMod n)) (cu (0 : ZMod n)) (sa (-1)) (sb (-1)) = _
        rw [cu_zero, su_zero, sab.2.2.1, sab.2.2.2, neg_zero]
      have e2 : (![0, 0, 1, -1] : Fin 4 → ℝ) ⬝ᵥ x = x 2 - x 3 := by rw [dot4]; simp; ring
      have e3 : (![0, 0, 1, -1] : Fin 4 → ℝ) ⬝ᵥ (![0, 0, 1, -1] : Fin 4 → ℝ) = 2 := by rw [dot4]; simp; norm_num
      rw [e1, e2, e3]
      conv_lhs => rw [four_ex x]
      rw [BM_vec]
      funext j; fin_cases j <;> simp
  · obtain rfl : d = .sr i := h1
    obtain rfl : e = 1 := h2
    have c := cs_sq i
    have e1 : tt ((.sr i : DihedralGroup n), (1 : ℤˣ)) = BM (cu i) (-su i) (-su i) (-cu i) 1 0 := by
      show BM _ _ _ _ (sa 1) (sb 1) = _
      rw [sab.1, sab.2.1]
    rw [e1]
    generalize cu i = a at *
    generalize su i = b at *
    by_cases q : a = 1
    · subst q
      have b0 : b = 0 := by have : b * b = 0 := by linarith
                            exact mul_self_eq_zero.1 this
      subst b0
      refine ⟨(![0, 1, 0, 0] : Fin 4 → ℝ), fun q => ?_, fun x => ?_⟩
      · have := congrFun q (1 : Fin 4); simp at this
      · have e2 : (![0, 1, 0, 0] : Fin 4 → ℝ) ⬝ᵥ x = x 1 := by rw [dot4]; simp
        have e3 : (![0, 1, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (![0, 1, 0, 0] : Fin 4 → ℝ) = 1 := by rw [dot4]; simp
        rw [e2, e3]
        conv_lhs => rw [four_ex x]
        rw [BM_vec]
        funext j; fin_cases j <;> simp; ring
    · have q' : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm q)
      refine ⟨(![a - 1, -b, 0, 0] : Fin 4 → ℝ), fun r => ?_, fun x => ?_⟩
      · have := congrFun r (0 : Fin 4); simp at this; exact q (by linarith)
      · have e2 : (![a - 1, -b, 0, 0] : Fin 4 → ℝ) ⬝ᵥ x = (a - 1) * x 0 - b * x 1 := by rw [dot4]; simp; ring
        have e3 : (![a - 1, -b, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (![a - 1, -b, 0, 0] : Fin 4 → ℝ) = 2 * (1 - a) := by rw [dot4]; simp; linear_combination c
        obtain ⟨t, ht⟩ : ∃ t, t = 2 * ((a - 1) * x 0 - b * x 1) / (2 * (1 - a)) := ⟨_, rfl⟩
        have t1 : t * (1 - a) = (a - 1) * x 0 - b * x 1 := by rw [ht]; field_simp
        rw [e2, e3, ← ht]
        conv_lhs => rw [four_ex x]
        rw [BM_vec]
        funext j; fin_cases j
        · show a * x 0 + -b * x 1 = x 0 - t * (a - 1); linear_combination -t1
        · show -b * x 0 + -a * x 1 = x 1 - t * -b
          refine mul_left_cancel₀ q' ?_
          linear_combination (-b) * t1 + x 1 * c
        · show 1 * x 2 + 0 * x 3 = x 2 - t * 0; ring
        · show 0 * x 2 + 1 * x 3 = x 3 - t * 0; ring

theorem mir_of_refl {w : DihedralGroup n × ℤˣ} (h : IsRefl (tt w)) : Mir w := by
  obtain ⟨u, u0, hu⟩ := h
  have mn : ∀ x x' i j, (tt w *ᵥ x - x) i * (tt w *ᵥ x' - x') j = (tt w *ᵥ x - x) j * (tt w *ᵥ x' - x') i := fun x x' i j => by
    rw [hu, hu]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨d, e⟩ := w
  rcases d with i | i
  · have k1 := mn (![1, 0, 0, 0] : Fin 4 → ℝ) (![0, 1, 0, 0] : Fin 4 → ℝ) (0 : Fin 4) (1 : Fin 4)
    simp only [tt, BM_vec, Pi.sub_apply] at k1
    simp at k1
    have c := cs_sq i
    have a1 : cu i = 1 := by nlinarith
    have a2 : su i = 0 := by rw [a1] at c; exact mul_self_eq_zero.1 (by linarith)
    obtain rfl := cs_inj a1 a2
    rcases Int.units_eq_one_or e with rfl | rfl
    · exfalso
      have : tt ((.r 0 : DihedralGroup n), (1 : ℤˣ)) = 1 := tt_one
      have h1 := hu u
      rw [this, Matrix.one_mulVec, mul_div_assoc, div_self (fun q => u0 (dotProduct_self_eq_zero.1 q)), mul_one] at h1
      refine u0 (funext fun j => ?_)
      have := congrFun h1 j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      show u j = 0; linarith
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases Int.units_eq_one_or e with rfl | rfl
    · exact Or.inr ⟨rfl, i, rfl⟩
    · exfalso
      have k1 := mn (![0, 0, 1, 0] : Fin 4 → ℝ) (![1, 0, 0, 0] : Fin 4 → ℝ) (2 : Fin 4) (0 : Fin 4)
      have k2 := mn (![0, 0, 1, 0] : Fin 4 → ℝ) (![0, 1, 0, 0] : Fin 4 → ℝ) (2 : Fin 4) (1 : Fin 4)
      simp only [tt, BM_vec, Pi.sub_apply, sab.2.2.1, sab.2.2.2] at k1 k2
      simp at k1 k2
      linarith

/-- a reflection matrix is a mirror of the Euclidean space -/
theorem mirror_of {G : Type} [Group G] {ρ : G →* Matrix.orthogonalGroup (Fin (3 + 1)) ℝ} {g : G} (h : IsRefl (ρ g).1) : IsMirror (isoM ρ g) := by
  obtain ⟨u, u0, hu⟩ := h
  refine ⟨pE u, fun k => u0 (congrArg WithLp.ofLp k), LinearIsometryEquiv.ext fun x => ?_⟩
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have i1 : ⟪(pE u : Ed (3 + 1)), x⟫_ℝ = u ⬝ᵥ x.ofLp := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have i2 : (‖(pE u : Ed (3 + 1))‖ : ℝ) ^ 2 = u ⬝ᵥ u := by rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have e1 : isoM ρ g x = pE ((ρ g).1 *ᵥ x.ofLp) := rfl
  rw [e1, hu]
  refine congrArg pE (a₂ := -(2 • ((⟪(pE u : Ed (3 + 1)), x⟫_ℝ / (‖(pE u : Ed (3 + 1))‖ : ℝ) ^ 2) • u) - x.ofLp)) ?_
  rw [i1, i2]
  funext k; simp only [two_nsmul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ## 3. The action on names, points and forms -/

theorem ot_mul (g g' : DihedralGroup n) : ot (g * g') = dact n g (ot g') := by
  rcases g with i | i <;> rcases g' with j | j
  · rw [DihedralGroup.r_mul_r, dact_r]; show i + j + 1 = j + 1 + i; ring
  · rw [DihedralGroup.r_mul_sr, dact_r]; show -(j - i) - 1 = -j - 1 + i; ring
  · rw [DihedralGroup.sr_mul_r, dact_sr]; show -(i + j) - 1 = -(j + 1) - i; ring
  · rw [DihedralGroup.sr_mul_sr, dact_sr]; show j - i + 1 = -(-j - 1) - i; ring
theorem oq_mul (g g' : DihedralGroup n) : oq (g * g') = dact n g (oq g') := by
  rcases g with i | i <;> rcases g' with j | j
  · rw [DihedralGroup.r_mul_r, dact_r]; show i + j - 1 = j - 1 + i; ring
  · rw [DihedralGroup.r_mul_sr, dact_r]; show -(j - i) + 1 = -j + 1 + i; ring
  · rw [DihedralGroup.sr_mul_r, dact_sr]; show -(i + j) + 1 = -(j - 1) - i; ring
  · rw [DihedralGroup.sr_mul_sr, dact_sr]; show j - i - 1 = -(-j + 1) - i; ring

/-- the isometry t(d) on the vectors `(1, x)` -/
noncomputable def T3 : DihedralGroup n → EV 3 → EV 3
  | .r i, u => ![u 0, cu i * u 1 + -su i * u 2, su i * u 1 + cu i * u 2]
  | .sr i, u => ![u 0, cu i * u 1 + -su i * u 2, -su i * u 1 + -cu i * u 2]

theorem T3_lin (d : DihedralGroup n) (a b : ℝ) (u v : EV 3) : T3 d (a • u + b • v) = a • T3 d u + b • T3 d v := by
  rcases d with i | i <;> funext j <;> fin_cases j <;> simp [T3] <;> ring

theorem QQ_mul {F F' : ZMod n → Fin 2 → ℝ} {d : DihedralGroup n} (hF : ∀ k, fh F' (dact n d k) = T3 d (fh F k)) (g : DihedralGroup n) (b : Bool) : QQ F' (d * g) b = T3 d (QQ F g b) := by
  cases b
  · simp only [QQ, vx_mul, ot_mul, oq_mul, hF]
    have := T3_lin d 1 (1 / 16) ((3 / 4 : ℝ) • fh F (vx g) + (3 / 16 : ℝ) • fh F (ot g)) (fh F (oq g))
    rw [one_smul, one_smul, T3_lin] at this
    exact this.symm
  · simp only [QQ, vx_mul, ot_mul, hF, T3_lin]

/-- the action on the names of the facets -/
def fa (w : DihedralGroup n × ℤˣ) : Fn n → Fn n
  | .inl (.inl k) => .inl (.inl (de w.1 k))
  | .inl (.inr (.inl k)) => .inl (.inr (.inl (dact n w.1 k)))
  | .inl (.inr (.inr g)) => .inl (.inr (.inr (w.1 * g)))
  | .inr (some e) => .inr (some (w.2 * e))
  | .inr none => .inr none
/-- the action on the names of the vertices -/
def va (w : DihedralGroup n × ℤˣ) : Vn n → Vn n
  | .inl k => .inl (dact n w.1 k)
  | .inr v => .inr ((w.1 * v.1.1, w.2 * v.1.2), v.2)

theorem fa_one (f : Fn n) : fa 1 f = f := by
  rcases f with (k | k | g) | (_ | e)
  · show Sum.inl (Sum.inl (k + 0)) = _; rw [add_zero]
  · show Sum.inl (Sum.inr (Sum.inl (dact n 1 k))) = _; rw [map_one]; rfl
  · show Sum.inl (Sum.inr (Sum.inr (1 * g))) = _; rw [one_mul]
  · rfl
  · show Sum.inr (some (1 * e)) = _; rw [one_mul]
theorem fa_mul (w w' : DihedralGroup n × ℤˣ) (f : Fn n) : fa (w * w') f = fa w (fa w' f) := by
  rcases f with (k | k | g) | (_ | e)
  · have : de (w.1 * w'.1) k = de w.1 (de w'.1 k) := by
      have := ex_mul (w.1 * w'.1) (.r k); rw [mul_assoc, ex_mul, ex_mul] at this; exact this.symm
    show Sum.inl (Sum.inl (de (w.1 * w'.1) k)) = _; rw [this]; rfl
  · show Sum.inl (Sum.inr (Sum.inl (dact n (w.1 * w'.1) k))) = _; rw [map_mul]; rfl
  · show Sum.inl (Sum.inr (Sum.inr (w.1 * w'.1 * g))) = _; rw [mul_assoc]; rfl
  · rfl
  · show Sum.inr (some (w.2 * w'.2 * e)) = _; rw [mul_assoc]; rfl
theorem va_one (v : Vn n) : va 1 v = v := by
  rcases v with k | ⟨⟨g, e⟩, b⟩
  · show Sum.inl (dact n 1 k) = _; rw [map_one]; rfl
  · show Sum.inr ((1 * g, 1 * e), b) = _; rw [one_mul, one_mul]
theorem va_mul (w w' : DihedralGroup n × ℤˣ) (v : Vn n) : va (w * w') v = va w (va w' v) := by
  rcases v with k | ⟨⟨g, e⟩, b⟩
  · show Sum.inl (dact n (w.1 * w'.1) k) = _; rw [map_mul]; rfl
  · show Sum.inr ((w.1 * w'.1 * g, w.2 * w'.2 * e), b) = _; rw [mul_assoc, mul_assoc]; rfl

theorem zz_fwd (w : DihedralGroup n × ℤˣ) {f : Fn n} {v : Vn n} (h : ZZ f v) : ZZ (fa w f) (va w v) := by
  obtain ⟨d, e⟩ := w
  rcases f with (k | k | g) | (_ | e') <;> rcases v with j | ⟨⟨g', e1⟩, b⟩
  · show dact n d j = de d k ∨ dact n d j = de d k + 1
    rcases d with i | i <;> rcases (show j = k ∨ j = k + 1 from h) with rfl | rfl
    · exact Or.inl rfl
    · right; rw [dact_r]; show k + 1 + i = k + i + 1; ring
    · right; rw [dact_sr]; show -j - i = -j - i - 1 + 1; ring
    · left; rw [dact_sr]; show -(k + 1) - i = -k - i - 1; ring
  · exact ⟨h.1, by show ex (d * g') = de d k; rw [ex_mul, show ex g' = k from h.2]⟩
  · show dact n d j = dact n d k; rw [show j = k from h]
  · exact ⟨h.1, by show vx (d * g') = dact n d k; rw [vx_mul, show vx g' = k from h.2]⟩
  · show dact n d j = vx (d * g); rw [vx_mul, show j = vx g from h]
  · show d * g' = d * g; rw [show g' = g from h]
  · exact h.elim
  · exact trivial
  · exact trivial
  · show e * e1 = e * e'; rw [show e1 = e' from h]

theorem zz_iff (w : DihedralGroup n × ℤˣ) (f : Fn n) (v : Vn n) : ZZ (fa w f) (va w v) ↔ ZZ f v := by
  refine ⟨fun h => ?_, zz_fwd w⟩
  have := zz_fwd w⁻¹ h
  rwa [← fa_mul, ← va_mul, inv_mul_cancel, fa_one, va_one] at this

theorem zz_col (w : DihedralGroup n × ℤˣ) {f : Fn n} {v} (h : ZZ f (.inr v)) (h' : ZZ (fa w f) (.inr v)) : fa w f = f := by
  rcases f with (k | k | g) | (_ | e')
  · show Sum.inl (Sum.inl (de w.1 k)) = _
    rw [← (show v.2 = true ∧ ex v.1.1 = de w.1 k from h').2, (show v.2 = true ∧ ex v.1.1 = k from h).2]
  · show Sum.inl (Sum.inr (Sum.inl (dact n w.1 k))) = _
    rw [← (show v.2 = false ∧ vx v.1.1 = dact n w.1 k from h').2, (show v.2 = false ∧ vx v.1.1 = k from h).2]
  · show Sum.inl (Sum.inr (Sum.inr (w.1 * g))) = _
    rw [← (show v.1.1 = w.1 * g from h'), show v.1.1 = g from h]
  · rfl
  · show Sum.inr (some (w.2 * e')) = _
    rw [← (show v.1.2 = w.2 * e' from h'), show v.1.2 = e' from h]

/-- an element that takes one end of an edge to the other end is a reflection -/
theorem edge_mir (w : DihedralGroup n × ℤˣ) (v : (DihedralGroup n × ℤˣ) × Bool) (h : PT4.Jc.Edg (ZZ (n := n)) v ((w.1 * v.1.1, w.2 * v.1.2), v.2)) : Mir w := by
  obtain ⟨d, e⟩ := w; obtain ⟨⟨g, e'⟩, b⟩ := v
  rcases edg_same h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨mul_eq_right.1 h1, ?_⟩
    have : ∀ e e' : ℤˣ, e * e' = -e' → e = -1 := by decide
    exact this _ _ h2
  · refine Or.inr ⟨mul_eq_right.1 h1, ?_⟩
    rcases d with j | j
    · exfalso
      rcases g with i | i <;> rcases h2 with q | q <;> cases q
    · exact ⟨j, rfl⟩

theorem mir_sq {w : DihedralGroup n × ℤˣ} (h : Mir w) : w * w = 1 := by
  obtain ⟨d, e⟩ := w
  rcases h with ⟨h1, h2⟩ | ⟨h2, i, h1⟩
  · obtain rfl : d = 1 := h1
    obtain rfl : e = -1 := h2
    exact Prod.ext (one_mul _) (show (-1 : ℤˣ) * -1 = 1 by decide)
  · obtain rfl : d = .sr i := h1
    obtain rfl : e = 1 := h2
    refine Prod.ext ?_ (one_mul _)
    show DihedralGroup.sr i * .sr i = 1
    rw [DihedralGroup.sr_mul_sr, sub_self]; rfl

end

/-! ## 4. New names -/

theorem pol_re {m : ℕ} {ι ι' φ : Type} [Fintype ι] [Fintype ι'] [Fintype φ] {x : ι → EV m} {h : φ → EV m} (P : Pol x h) (σ : ι' ≃ ι) : Pol (fun i => x (σ i)) h where
  nn f i := P.nn f _
  pos := by obtain ⟨l, hl⟩ := P.pos; exact ⟨l, fun i => hl _⟩
  nz f := by obtain ⟨i, hi⟩ := P.nz f; exact ⟨σ.symm i, by rwa [σ.apply_symm_apply]⟩
  kv i y H := P.kv _ y H
  kf f y H := P.kf f y fun i q => by have := H (σ.symm i); rw [σ.apply_symm_apply] at this; exact this q
  iv i j c e := σ.injective (P.iv _ _ c e)
  jf f g c e := P.jf f g c e
  comp y H := by
    obtain ⟨c, c0, hc⟩ := P.comp y H
    exact ⟨fun i => c (σ i), fun i => c0 _, hc.trans (Equiv.sum_comp σ fun i => c i • x i).symm⟩

theorem edg_re {A G G' Φ : Type} {Z : Φ → A ⊕ G → Prop} (J : G' ≃ G) (v w : G') : PT4.Jc.Edg (fun f u => Z f (Sum.map id J u)) v w ↔ PT4.Jc.Edg Z (J v) (J w) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => h1 (J.injective q), fun u hu => ?_⟩
    rcases u with a | g
    · rcases h2 (.inl a) hu with q | q <;> cases q
    · obtain ⟨g, rfl⟩ := J.surjective g
      rcases h2 (.inr g) hu with q | q <;> cases q
      exacts [Or.inl rfl, Or.inr rfl]
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => h1 (congrArg J q), fun u hu => ?_⟩
    rcases u with a | g
    · rcases h2 (.inl a) hu with q | q <;> cases q
    · rcases h2 (.inr (J g)) hu with q | q
      · exact Or.inl (congrArg Sum.inr (J.injective (Sum.inr.inj q)))
      · exact Or.inr (congrArg Sum.inr (J.injective (Sum.inr.inj q)))

/-- a group that is embedded in `W` acts freely on `W × Bool` -/
theorem free_names {G W : Type} [Group G] [Group W] [Finite W] (ψ : G →* W) (hψ : Function.Injective ψ) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nontrivial Q) (J : G × Q ≃ W × Bool), ∀ (g : G) v, J (sh g v) = (ψ g * (J v).1, (J v).2) := by
  classical
  let Q0 := Quotient (QuotientGroup.rightRel ψ.range)
  have fQ : Finite Q0 := Quotient.finite _
  let j : G × (Q0 × Bool) → W × Bool := fun p => (ψ p.1 * p.2.1.out, p.2.2)
  have jb : Function.Bijective j := by
    constructor
    · rintro ⟨g, q, b⟩ ⟨g', q', b'⟩ e
      have e1 : ψ g * q.out = ψ g' * q'.out := congrArg Prod.fst e
      have e2 : b = b' := congrArg Prod.snd e
      have qq : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        refine Quotient.sound ((QuotientGroup.rightRel_apply).2 ⟨g'⁻¹ * g, ?_⟩)
        rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, e1, inv_mul_cancel_left]
      subst qq e2
      rw [hψ (mul_right_cancel e1)]
    · rintro ⟨w, b⟩
      obtain ⟨g, hg⟩ := (QuotientGroup.rightRel_apply).1 (Quotient.mk_out (s := QuotientGroup.rightRel ψ.range) w)
      exact ⟨(g, Quotient.mk _ w, b), Prod.ext (by show ψ g * _ = w; rw [hg, inv_mul_cancel_right]) rfl⟩
  refine ⟨Q0 × Bool, Fintype.ofFinite _, ⟨⟨(Quotient.mk _ 1, true), (Quotient.mk _ 1, false), fun q => by have := congrArg Prod.snd q; cases this⟩⟩, Equiv.ofBijective j jb, fun g v => Prod.ext ?_ rfl⟩
  show ψ (g * v.1) * v.2.1.out = ψ g * (ψ v.1 * v.2.1.out)
  rw [map_mul, mul_assoc]

/-! ## 5. The carrier -/

section
variable {n : ℕ} [NeZero n] {G ν : Type} [Group G] [Fintype G] {S : Set (ν → ℝ)} [MulAction G S]

theorem xx_reg {F : S → ZMod n → Fin 2 → ℝ} (rF : ∀ k i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => F y k i) (v : Vn n) (a : Fin 5) : PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => xx (F y) v a := by
  have rc : ∀ q : ℚ, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun _ => (q : ℝ) := fun q => ⟨MvPolynomial.C q, 1, fun y => by simp⟩
  have r1 : ∀ c : ℝ, (∃ q : ℚ, (q : ℝ) = c) → PT4.G.Reg (Subtype.val : S → ν → ℝ) fun _ => c := fun c ⟨q, e⟩ => by rw [← e]; exact rc q
  have rf : ∀ k (i : Fin 3), PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => fh (F y) k i := fun k i => by
    fin_cases i
    exacts [r1 1 ⟨1, by norm_num⟩, rF k 0, rF k 1]
  have rq : ∀ g b (i : Fin 3), PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => QQ (F y) g b i := fun g b i => by
    cases b
    · exact ((PT4.GConv.reg_mul (r1 (3 / 4) ⟨3 / 4, by norm_num⟩) (rf (vx g) i)).add' (PT4.GConv.reg_mul (r1 (3 / 16) ⟨3 / 16, by norm_num⟩) (rf (ot g) i))).add' (PT4.GConv.reg_mul (r1 (1 / 16) ⟨1 / 16, by norm_num⟩) (rf (oq g) i))
    · exact (PT4.GConv.reg_mul (r1 (5 / 8) ⟨5 / 8, by norm_num⟩) (rf (vx g) i)).add' (PT4.GConv.reg_mul (r1 (3 / 8) ⟨3 / 8, by norm_num⟩) (rf (ot g) i))
  have rs : ∀ e, (∃ q : ℚ, (q : ℝ) = sa e) ∧ ∃ q : ℚ, (q : ℝ) = sb e := fun e => by
    rcases units_two e with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b]
    exacts [⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩, ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩]
  rcases v with k | v
  · fin_cases a
    exacts [rf k 0, rf k 1, rf k 2, r1 0 ⟨0, by norm_num⟩, r1 0 ⟨0, by norm_num⟩]
  · fin_cases a
    exacts [rq _ _ 0, rq _ _ 1, rq _ _ 2, r1 _ (rs _).1, r1 _ (rs _).2]

/-- **THE CARRIER** (Lemma 8.18; `carrier_of_polygons` in `KeptLemmas.lean` has the words of the paper) -/
theorem kept_carrier (hn : 3 ≤ n) (th : G →* DihedralGroup n) (ch : G →* ℤˣ) (hi : Function.Injective fun g => (th g, ch g)) {F : S → ZMod n → Fin 2 → ℝ} {l : S → ZMod n → EV 3}
    (h : ∀ y, PolyD (F y) (l y)) (rF : ∀ k i, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => F y k i) (hF : ∀ (g : G) y k, fh (F (g • y)) (dact n (th g) k) = T3 (th g) (fh (F y) k)) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : S → V → Fin (3 + 1) → ℝ) (V0 : Set V) (e : ZMod n → V) (A B : Set V),
      GCarrier (isoM (rho.comp (th.prod ch))) S pm X V0 ∧ Function.Injective e ∧ (∀ k, e k ∉ V0) ∧ (∀ y k, X y (e k) = (![F y k 0, F y k 1, 0, 0] : Fin 4 → ℝ)) ∧ (∀ g k, pm g (e k) = e (dact n (th g) k)) ∧
      (∀ y, PT4Fin.IsFacet (X y) A ∧ PT4Fin.IsFacet (X y) B) ∧ (∀ k, e k ∈ A ∧ e k ∈ B) ∧ (∀ v ∈ A, v ∈ B → ∃ k, v = e k) ∧ (∃ v ∈ V0, v ∈ A) ∧ ∃ v ∈ V0, v ∈ B := by
  classical
  let ψ : G →* DihedralGroup n × ℤˣ := th.prod ch
  have hψ : Function.Injective ψ := hi
  let ρ : G →* Matrix.orthogonalGroup (Fin (3 + 1)) ℝ := rho.comp ψ
  obtain ⟨Q, fQ, nQ, J, hJ⟩ := free_names ψ hψ
  let actA : MulAction G (ZMod n) := MulAction.compHom (ZMod n) ((dact n).comp th)
  let actF : MulAction G (Fn n) := { smul := fun g f => fa (ψ g) f, one_smul := fun f => by show fa (ψ 1) f = f; rw [map_one, fa_one], mul_smul := fun g g' f => by show fa (ψ (g * g')) f = fa (ψ g) (fa (ψ g') f); rw [map_mul, fa_mul] }
  let σ : ZMod n ⊕ (G × Q) ≃ Vn n := Equiv.sumCongr (Equiv.refl _) J
  have σe : ∀ u, σ u = Sum.map id J u := fun u => by rcases u with a | a <;> rfl
  have σa : ∀ g u, σ (av g u) = va (ψ g) (σ u) := fun g u => by
    rcases u with a | a
    · rfl
    · show Sum.inr (J (sh g a)) = _; rw [hJ]; rfl
  let Z : Fn n → ZMod n ⊕ (G × Q) → Prop := fun f u => ZZ f (Sum.map id J u)
  have Zs : ∀ f u, Z f u ↔ ZZ f (σ u) := fun f u => by rw [σe]
  let x : S → ZMod n ⊕ (G × Q) → EV (3 + 2) := fun y u => xx (F y) (σ u)
  let e4 : Ed (3 + 1) ≃ₗ[ℝ] (Fin (3 + 1) → ℝ) := WithLp.linearEquiv 2 ℝ _
  let Al : G →* ((Fin (3 + 1) → ℝ) ≃ₗ[ℝ] (Fin (3 + 1) → ℝ)) :=
    { toFun := fun g => (e4.symm.trans (isoM ρ g).toLinearEquiv).trans e4
      map_one' := LinearEquiv.ext fun z => by show ((isoM ρ 1) (pE z)).ofLp = z; rw [map_one]; rfl
      map_mul' := fun g g' => LinearEquiv.ext fun z => by show ((isoM ρ (g * g')) (pE z)).ofLp = _; rw [map_mul]; rfl }
  have hA : ∀ g z, isoM ρ g (pE z) = pE (Al g z) := fun _ _ => rfl
  have Alv : ∀ g z, Al g z = tt (ψ g) *ᵥ z := fun _ _ => rfl
  have x0 : ∀ y v, x y v 0 = 1 := fun y v => xx_0 _
  have ptx : ∀ y v a, pt (x y) v a = xx (F y) (σ v) (Fin.succ a) := fun y v a => by
    show (x y v 0)⁻¹ • Fin.tail (x y v) a = _; rw [x0, inv_one, one_smul]; rfl
  have TA3 : ∀ g u a b, TA Al g (pk u a b) = pk (T3 (th g) u) (sa (ch g) * a + sb (ch g) * b) (sb (ch g) * a + sa (ch g) * b) := fun g u a b => by
    rw [PT4.Syd.TA_ap]
    have t : Fin.tail (pk u a b) = (![u 1, u 2, a, b] : Fin 4 → ℝ) := by funext i; fin_cases i <;> rfl
    rw [t, Alv]
    have e : ψ g = (th g, ch g) := rfl
    rw [e]
    rcases th g with i | i
    · rw [show tt ((.r i : DihedralGroup n), ch g) = BM (cu i) (-su i) (su i) (cu i) (sa (ch g)) (sb (ch g)) from rfl, BM_vec]
      funext j; fin_cases j <;> rfl
    · rw [show tt ((.sr i : DihedralGroup n), ch g) = BM (cu i) (-su i) (-su i) (-cu i) (sa (ch g)) (sb (ch g)) from rfl, BM_vec]
      funext j; fin_cases j <;> rfl
  have Ed' : ∀ v w, PT4.Jc.Edg Z v w ↔ PT4.Jc.Edg (ZZ (n := n)) (J v) (J w) := edg_re J
  have act : GAct (Q := Q) (A := ZMod n) Z := ⟨fun g f u => by
      rw [Zs, Zs, σa]; exact zz_iff (ψ g) f (σ u), fun g f v a b => zz_col (ψ g) a b⟩
  have C := carrier_of (D := 3) (Q := Q) (A := ZMod n) (Φ := Fn n) (isoM ρ) Al hA (S := S) (x := x) (l := fun y => hh (F y) (l y)) (Z := Z)
    (fun y => pol_re (hub_pol hn (h y)) σ) (fun y f v => by rw [Zs]; exact (hx hn (h y) f (σ v)).2)
    (fun v a => by
      have := xx_reg rF (σ v) (Fin.succ a)
      refine (congrArg _ (funext fun y => ?_)).mp this; exact (ptx y v a).symm)
    (fun g => four (J g))
    (fun g g' => by
      have := conn (J g) (J g')
      have := Relation.ReflTransGen.lift J.symm (r := PT4.Jc.Edg (ZZ (n := n))) (p := PT4.Jc.Edg Z) (fun a b q => (Ed' _ _).2 (by rwa [J.apply_symm_apply, J.apply_symm_apply])) _ _ this
      change Relation.ReflTransGen (PT4.Jc.Edg Z) (J.symm (J g)) (J.symm (J g')) at this
      rwa [J.symm_apply_apply, J.symm_apply_apply] at this)
    (fun y a z H => hub_kv hn (h y) (.inl a) z fun f q => H f q (by obtain ⟨v, hv⟩ := has_sp hn (h y) f; exact ⟨J.symm v, by show ZZ f (.inr (J (J.symm v))); rwa [J.apply_symm_apply]⟩))
    act (fun g y v => by
      show xx (F (g • y)) (σ (av g v)) = TA Al g (xx (F y) (σ v))
      rw [σa]
      rcases σ v with k | ⟨⟨d, e⟩, b⟩
      · show pk (fh (F (g • y)) (dact n (th g) k)) 0 0 = TA Al g (pk (fh (F y) k) 0 0)
        rw [TA3, hF]; congr 1 <;> ring
      · show pk (QQ (F (g • y)) (th g * d) b) (sa (ch g * e)) (sb (ch g * e)) = TA Al g (pk (QQ (F y) d b) (sa e) (sb e))
        rw [TA3, QQ_mul (hF g y), (sab_mul _ _).1, (sab_mul _ _).2]; congr 1; ring)
    (fun y v => by rw [x0]; exact one_pos)
    (fun g v q => by
      rw [Ed', hJ] at q
      have m := edge_mir (ψ g) (J v) q
      have g2 : g * g = 1 := hψ (by rw [map_mul, mir_sq m, map_one])
      refine ⟨mirror_of (refl_of_mir m), g2, fun f a b => ?_⟩
      refine act.col g f v a ?_
      have := (act.zg g f (.inr (sh g v))).2 b
      have e : av (A := ZMod n) g (.inr (sh g v)) = .inr v := by
        show Sum.inr (sh g (sh g v)) = _; congr 1; exact Prod.ext (by show g * (g * v.1) = v.1; rw [← mul_assoc, g2, one_mul]) rfl
      rwa [e] at this)
  have fi : ∀ y f, PT4Fin.IsFacet (pt (x y)) {u | Z f u} := fun y f => (facet_iff (pol_re (hub_pol hn (h y)) σ) (fun a => by show 0 < x y a 0; rw [x0]; exact one_pos) (fun f a => by rw [Zs]; exact (hx hn (h y) f (σ a)).2) _).2 ⟨f, rfl⟩
  refine ⟨_, inferInstance, avH, fun y => pt (x y), Set.range Sum.inr, Sum.inl, {u | Z (.inr (some 1)) u}, {u | Z (.inr (some (-1))) u}, C, Sum.inl_injective, ?_, fun y k => ?_, fun _ _ => rfl, fun y => ⟨fi y _, fi y _⟩, fun k => ⟨trivial, trivial⟩, ?_, ?_, ?_⟩
  · rintro k ⟨v, hv⟩; cases hv
  · funext a
    show pt (x y) (Sum.inl k) a = _
    rw [ptx]; fin_cases a <;> rfl
  · rintro (k | v) a b
    · exact ⟨k, rfl⟩
    · exact absurd ((show (J v).1.2 = 1 from a).symm.trans b) (by decide)
  · exact ⟨_, ⟨J.symm ((1, 1), true), rfl⟩, by show (J (J.symm _)).1.2 = 1; rw [J.apply_symm_apply]⟩
  · exact ⟨_, ⟨J.symm ((1, -1), true), rfl⟩, by show (J (J.symm _)).1.2 = -1; rw [J.apply_symm_apply]⟩

/-- no reflection fixes a point, in the words of the engine -/
theorem kept_nofix {m : ℕ} {S : Set (Fin m → ℝ)} [MulAction G S] (th : G →* DihedralGroup n) (ch : G →* ℤˣ) (H : ∀ g, g ≠ 1 → ∀ y : S, g • y = y → th g ≠ 1 ∧ ∀ i, th g = .sr i → ch g = -1) :
    NoFix (rho.comp (th.prod ch)) S := fun g hg y hy => by
  have m : Mir (th g, ch g) := mir_of_refl hg
  have g1 : g ≠ 1 := fun q => by
    subst q; rw [map_one, map_one] at m
    rcases m with ⟨-, q⟩ | ⟨-, i, q⟩
    · exact absurd (show (1 : ℤˣ) = -1 from q) (by decide)
    · cases q
  obtain ⟨a, b⟩ := H g g1 y hy
  rcases m with ⟨q, -⟩ | ⟨q, i, hi⟩
  · exact a q
  · have := (b i hi).symm.trans q; exact absurd this (by decide)
end

end NamelessShapes.KeptExact

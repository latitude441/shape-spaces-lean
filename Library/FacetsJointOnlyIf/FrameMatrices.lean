/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Tokens
public import Library.FacetsJointOnlyIf.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The joint frame map of m marked facets is null-homotopic in W_m, for a family of 4-polytopes, in a class of functions.

(1) The face sums of the flag of the corner move on segments to (a, b - a, c' - a, d - a, p) (triangular table of forms), then a moves on a segment to c_i: with the forms n_1, n_2, n_3 of the flag, sigma, and the form of the facet the columns b - a, c' - a, d - a, z, p are triangular. All last columns are equal at all times, so `flags_rel` and `move` give C_i.
(2) With E = 1 - E_40: V_i E = (M_i, p), so A_i + 1 = E^-1 C_i E, and N_i = the upper left 4x4 block of E^-1 H_i E joins A_i to a constant matrix in GL_4.
(3) `tokens` moves the points c_i. Let v_i be the coordinates of the moving point minus p in the frame M_i0. Then v_i is not 0, no v_i is a positive multiple of v_j, v_i = A_i e_0 at the start and v_i is constant at the end.
(4) L(q) = the matrix of the left multiplication by the quaternion q: L(q) e_0 = q, L(q)^T L(q) = |q|^2. With u_i = N_i e_0 the matrix |u_i|^-2 L(v_i) L(u_i)^T N_i is A_i at the start, constant at the end, invertible, and its first column is v_i.

Notes on the statements. S is any non-empty type, no topology is used. `NullW` is imported and not changed. No cited theorem.

=== STATEMENTS
* corner_p, corner_c, two, core : The joint frame map of m marked facets is null-homotopic in W_m, for a family of 4-polytopes, in a class of functions.
-/

/-! # Facets joint only if: frame matrices

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.GConv (Vf rk)

open PT4.Au (Fl)

open PT4.Jc (FunCls)

open PT4.Jl (mem_congr cls_sum cls_neg cls_sub cls_dot)

open PT4.Jo (M5 Ok colM tri bs vf_form bs_zero bs_pos Chn flw col_mul conv_pos seg dot_seg seg_zero seg_one)

open PT4.Dm PT4.Fp

open PT4.Mf (M4 NullW)

variable {S : Type} {G : Set (I × S → ℝ)}

section

variable {V : Type} [Fintype V] {x : S → V → EV 5}

theorem corner_p (hG : HCls G) (hx : ∀ v, VF (bc G) fun y => x y v) {f : ℕ → Set V} (hf : ∀ y, Chn (x y) f) {a b c d : V} (ha : a ∈ f 1) (hb : b ∈ f 2) (hb' : b ∉ f 1) (hc : c ∈ f 3) (hc' : c ∉ f 2) (hd : d ∈ f 4) (hd' : d ∉ f 3)
    (h0 : f 0 = ∅) {pa pb pc pd q : S → EV 5} (ca : VF (bc G) pa) (cb : VF (bc G) pb) (cc : VF (bc G) pc) (cd : VF (bc G) pd) (cq : VF (bc G) q)
    (ka : ∀ y, ∃ k : ℝ, 0 < k ∧ pa y = k • x y a) (kb : ∀ y, ∃ k : ℝ, 0 < k ∧ pb y = k • x y b) (kc : ∀ y, ∃ k : ℝ, 0 < k ∧ pc y = k • x y c) (kd : ∀ y, ∃ k : ℝ, 0 < k ∧ pd y = k • x y d) (kq : ∀ y n, (∀ v ∈ f 4, n ⬝ᵥ x y v = 0) → (∀ v, v ∉ f 4 → 0 < n ⬝ᵥ x y v) → 0 < n ⬝ᵥ q y) :
    ∃ U : I × S → M5, MF G U ∧ (∀ z, (U z).det ≠ 0) ∧ (∀ y, U (0, y) = colM (flw (x y) f)) ∧ (∀ z i, U z i 4 = seg z.1 (bs (x z.2) (f 5)) (q z.2) i) ∧
      ∀ y, U (1, y) = colM ![pa y, pb y - pa y, pc y - pa y, pd y - pa y, q y] := by
  have cB : ∀ Z, VF (bc G) fun y => bs (x y) Z := vf_bs hG.bc hx
  have sb : ∀ {p q : S → EV 5}, VF (bc G) p → VF (bc G) q → VF (bc G) fun y => p y - q y := fun hp hq i => cls_sub hG.bc (hp i) (hq i)
  let U : I × S → M5 := fun z => colM ![seg z.1 (bs (x z.2) (f 1)) (pa z.2), seg z.1 (bs (x z.2) (f 2)) (pb z.2 - pa z.2), seg z.1 (bs (x z.2) (f 3)) (pc z.2 - pa z.2), seg z.1 (bs (x z.2) (f 4)) (pd z.2 - pa z.2), seg z.1 (bs (x z.2) (f 5)) (q z.2)]
  refine ⟨U, mf_colM fun j => ?_, fun z => ?_, fun y => ?_, fun z i => rfl, fun y => ?_⟩
  · fin_cases j
    exacts [vf_seg hG (cB (f 1)) ca, vf_seg hG (cB (f 2)) (sb cb ca), vf_seg hG (cB (f 3)) (sb cc ca), vf_seg hG (cB (f 4)) (sb cd ca), vf_seg hG (cB (f 5)) cq]
  · obtain ⟨t, y⟩ := z
    choose m m1 m2 using fun i : Fin 5 => vf_form (hf y i i.2).1
    have sub : ∀ {i k : ℕ}, k ≤ 5 → i ≤ k → f i ⊆ f k := fun hk hi => (hf y).sub hk hi
    have zr : ∀ (i : Fin 5) (k : ℕ), k ≤ i.1 → m i ⬝ᵥ bs (x y) (f k) = 0 := fun i k hk => bs_zero (m1 i) (sub (by omega) hk)
    have ps : ∀ (i : Fin 5), 0 < m i ⬝ᵥ bs (x y) (f (i.1 + 1)) := fun i => bs_pos (m1 i) (m2 i) (hf y i i.2).2.2
    have z1 : ∀ {p : EV 5} {v : V}, (∃ k : ℝ, 0 < k ∧ p = k • x y v) → ∀ i : Fin 5, v ∈ f i → m i ⬝ᵥ p = 0 := by
      rintro p v ⟨k, -, rfl⟩ i h; rw [dotProduct_smul, m1 i v h, smul_zero]
    have p1 : ∀ {p : EV 5} {v : V}, (∃ k : ℝ, 0 < k ∧ p = k • x y v) → ∀ i : Fin 5, v ∉ f i → 0 < m i ⬝ᵥ p := by
      rintro p v ⟨k, k0, rfl⟩ i h; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos k0 (m2 i v h)
    have za : ∀ i : Fin 5, 1 ≤ i.1 → m i ⬝ᵥ pa y = 0 := fun i h => z1 (ka y) i (sub (by omega) h ha)
    have zb : ∀ i : Fin 5, 2 ≤ i.1 → m i ⬝ᵥ pb y = 0 := fun i h => z1 (kb y) i (sub (by omega) h hb)
    have zc : ∀ i : Fin 5, 3 ≤ i.1 → m i ⬝ᵥ pc y = 0 := fun i h => z1 (kc y) i (sub (by omega) h hc)
    have zd : ∀ i : Fin 5, 4 ≤ i.1 → m i ⬝ᵥ pd y = 0 := fun i h => z1 (kd y) i (sub (by omega) h hd)
    let w : Fin 5 → EV 5 := ![seg t (bs (x y) (f 1)) (pa y), seg t (bs (x y) (f 2)) (pb y - pa y), seg t (bs (x y) (f 3)) (pc y - pa y), seg t (bs (x y) (f 4)) (pd y - pa y), seg t (bs (x y) (f 5)) (q y)]
    have o0 : ∀ i : Fin 5, 1 ≤ i.1 → m i ⬝ᵥ seg t (bs (x y) (f 1)) (pa y) = 0 := fun i h => by
      rw [dot_seg, zr i 1 h, za i h]; simp
    have o1 : ∀ i : Fin 5, 2 ≤ i.1 → m i ⬝ᵥ seg t (bs (x y) (f 2)) (pb y - pa y) = 0 := fun i h => by
      rw [dot_seg, dotProduct_sub, zr i 2 h, zb i h, za i (by omega)]; simp
    have o2 : ∀ i : Fin 5, 3 ≤ i.1 → m i ⬝ᵥ seg t (bs (x y) (f 3)) (pc y - pa y) = 0 := fun i h => by
      rw [dot_seg, dotProduct_sub, zr i 3 h, zc i h, za i (by omega)]; simp
    have o3 : ∀ i : Fin 5, 4 ≤ i.1 → m i ⬝ᵥ seg t (bs (x y) (f 4)) (pd y - pa y) = 0 := fun i h => by
      rw [dot_seg, dotProduct_sub, zr i 4 h, zd i h, za i (by omega)]; simp
    refine tri (w := w) (n := m) 1 (fun i j ij => ?_) fun i => ?_
    · have ij' : j.1 < i.1 := ij
      have hi := i.2
      show m i ⬝ᵥ w j = 0
      fin_cases j
      exacts [o0 i ij', o1 i ij', o2 i ij', o3 i ij', absurd ij' (by show ¬ 4 < i.1; omega)]
    · show m i ⬝ᵥ w i ≠ 0
      match i with
      | 0 => show m 0 ⬝ᵥ seg t (bs (x y) (f 1)) (pa y) ≠ 0; rw [dot_seg]; exact (conv_pos t (ps 0) (p1 (ka y) 0 (by show a ∉ f 0; rw [h0]; exact id))).ne'
      | 1 => show m 1 ⬝ᵥ seg t (bs (x y) (f 2)) (pb y - pa y) ≠ 0; rw [dot_seg, dotProduct_sub, za 1 le_rfl, sub_zero]; exact (conv_pos t (ps 1) (p1 (kb y) 1 hb')).ne'
      | 2 => show m 2 ⬝ᵥ seg t (bs (x y) (f 3)) (pc y - pa y) ≠ 0; rw [dot_seg, dotProduct_sub, za 2 (by decide), sub_zero]; exact (conv_pos t (ps 2) (p1 (kc y) 2 hc')).ne'
      | 3 => show m 3 ⬝ᵥ seg t (bs (x y) (f 4)) (pd y - pa y) ≠ 0; rw [dot_seg, dotProduct_sub, za 3 (by decide), sub_zero]; exact (conv_pos t (ps 3) (p1 (kd y) 3 hd')).ne'
      | 4 => show m 4 ⬝ᵥ seg t (bs (x y) (f 5)) (q y) ≠ 0; rw [dot_seg]; exact (conv_pos t (ps 4) (kq y _ (m1 4) (m2 4))).ne'
  · show colM _ = colM _
    congr 1; funext j
    fin_cases j <;> exact seg_zero _ _
  · show colM _ = colM _
    congr 1; funext j
    fin_cases j <;> exact seg_one _ _

end

/-- the point a moves to the centre of the facet -/
theorem corner_c (hG : HCls G) {pa pb pc pd q z : S → EV 5} (ca : VF (bc G) pa) (cb : VF (bc G) pb) (cc : VF (bc G) pc) (cd : VF (bc G) pd) (cq : VF (bc G) q) (cz : VF (bc G) z)
    (h : ∀ y, ∃ n1 n2 n3 sg l : EV 5, (0 < n1 ⬝ᵥ (pb y - pa y) ∧ n2 ⬝ᵥ (pb y - pa y) = 0 ∧ 0 < n2 ⬝ᵥ (pc y - pa y) ∧ n3 ⬝ᵥ (pb y - pa y) = 0 ∧ n3 ⬝ᵥ (pc y - pa y) = 0 ∧ 0 < n3 ⬝ᵥ (pd y - pa y)) ∧
      (sg ⬝ᵥ (pb y - pa y) = 0 ∧ sg ⬝ᵥ (pc y - pa y) = 0 ∧ sg ⬝ᵥ (pd y - pa y) = 0 ∧ 0 < sg ⬝ᵥ pa y ∧ 0 < sg ⬝ᵥ z y) ∧ l ⬝ᵥ (pb y - pa y) = 0 ∧ l ⬝ᵥ (pc y - pa y) = 0 ∧ l ⬝ᵥ (pd y - pa y) = 0 ∧ l ⬝ᵥ pa y = 0 ∧ l ⬝ᵥ z y = 0 ∧ 0 < l ⬝ᵥ q y) :
    ∃ U : I × S → M5, MF G U ∧ (∀ z, (U z).det ≠ 0) ∧ (∀ y, U (0, y) = colM ![pa y, pb y - pa y, pc y - pa y, pd y - pa y, q y]) ∧ (∀ z i, U z i 4 = q z.2 i) ∧ ∀ y, U (1, y) = colM ![z y, pb y - pa y, pc y - pa y, pd y - pa y, q y] := by
  have sb : ∀ {p q : S → EV 5}, VF (bc G) p → VF (bc G) q → VF (bc G) fun y => p y - q y := fun hp hq i => cls_sub hG.bc (hp i) (hq i)
  refine ⟨fun w => colM ![seg w.1 (pa w.2) (z w.2), pb w.2 - pa w.2, pc w.2 - pa w.2, pd w.2 - pa w.2, q w.2], mf_colM fun j => ?_, fun w => ?_, fun y => ?_, fun z i => rfl, fun y => ?_⟩
  · fin_cases j
    exacts [vf_seg hG ca cz, sb cb ca, sb cc ca, sb cd ca, cq]
  · obtain ⟨t, y⟩ := w
    obtain ⟨n1, n2, n3, sg, l, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5⟩, c1, c2, c3, c4, c5, c6⟩ := h y
    let r : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩
    let w : Fin 5 → EV 5 := ![seg t (pa y) (z y), pb y - pa y, pc y - pa y, pd y - pa y, q y]
    let m : Fin 5 → EV 5 := ![n1, n2, n3, sg, l]
    have lz : l ⬝ᵥ seg t (pa y) (z y) = 0 := by rw [dot_seg, c4, c5]; ring
    refine tri (w := w) (n := m) r (fun i j ij => ?_) fun i => ?_
    · have ij' : j.1 < i.1 := ij
      show m i ⬝ᵥ w (r j) = 0
      fin_cases i <;> fin_cases j <;> first | exact absurd ij' (by decide) | exact a2 | exact a4 | exact a5 | exact b1 | exact b2 | exact b3 | exact c1 | exact c2 | exact c3 | exact lz
    · show m i ⬝ᵥ w (r i) ≠ 0
      fin_cases i
      · exact a1.ne'
      · exact a3.ne'
      · exact a6.ne'
      · show sg ⬝ᵥ seg t (pa y) (z y) ≠ 0; rw [dot_seg]; exact (conv_pos t b4 b5).ne'
      · exact c6.ne'
  · show colM _ = colM _
    congr 1; funext j
    fin_cases j
    exacts [seg_zero _ _, rfl, rfl, rfl, rfl]
  · show colM _ = colM _
    congr 1; funext j
    fin_cases j
    exacts [seg_one _ _, rfl, rfl, rfl, rfl]

/-! ## 2. Matrices of size 4 -/
def bl (C : M5) : M4 := fun a b => C a.castSucc b.castSucc

theorem bl_det {C : M5} (h : Ok C) : (bl C).det ≠ 0 := by
  intro q
  obtain ⟨c, c0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  have r := fun i => congrFun hc i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, bl, Pi.zero_apply] at r
  have g0 : C 0 0 * c 0 + C 0 1 * c 1 + C 0 2 * c 2 + C 0 3 * c 3 = 0 := r 0
  have g1 : C 1 0 * c 0 + C 1 1 * c 1 + C 1 2 * c 2 + C 1 3 * c 3 = 0 := r 1
  have g2 : C 2 0 * c 0 + C 2 1 * c 1 + C 2 2 * c 2 + C 2 3 * c 3 = 0 := r 2
  have g3 : C 3 0 * c 0 + C 3 1 * c 1 + C 3 2 * c 2 + C 3 3 * c 3 = 0 := r 3
  have l0 : C 0 4 = 0 := h.c 0
  have l1 : C 1 4 = 0 := h.c 1
  have l2 : C 2 4 = 0 := h.c 2
  have l3 : C 3 4 = 0 := h.c 3
  have l4 : C 4 4 = 1 := h.c 4
  have v := Matrix.eq_zero_of_mulVec_eq_zero h.d (v := ![c 0, c 1, c 2, c 3, -(C 4 0 * c 0 + C 4 1 * c 1 + C 4 2 * c 2 + C 4 3 * c 3)]) (by
    funext i
    rw [mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases i
    · show C 0 0 * c 0 + C 0 1 * c 1 + C 0 2 * c 2 + C 0 3 * c 3 + C 0 4 * _ = 0; rw [l0, g0]; ring
    · show C 1 0 * c 0 + C 1 1 * c 1 + C 1 2 * c 2 + C 1 3 * c 3 + C 1 4 * _ = 0; rw [l1, g1]; ring
    · show C 2 0 * c 0 + C 2 1 * c 1 + C 2 2 * c 2 + C 2 3 * c 3 + C 2 4 * _ = 0; rw [l2, g2]; ring
    · show C 3 0 * c 0 + C 3 1 * c 1 + C 3 2 * c 2 + C 3 3 * c 3 + C 3 4 * _ = 0; rw [l3, g3]; ring
    · show C 4 0 * c 0 + C 4 1 * c 1 + C 4 2 * c 2 + C 4 3 * c 3 + C 4 4 * -(C 4 0 * c 0 + C 4 1 * c 1 + C 4 2 * c 2 + C 4 3 * c 3) = 0; rw [l4]; ring)
  refine c0 (funext fun i => ?_)
  fin_cases i
  exacts [congrFun v 0, congrFun v 1, congrFun v 2, congrFun v 3]

/-- the matrix 1 + r E_40 -/
def Er (r : ℝ) : M5 := !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; r, 0, 0, 0, 1]

theorem er_mul (r s : ℝ) : Er r * Er s = Er (r + s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Er, Matrix.mul_apply, Fin.sum_univ_five]

theorem er_zero : Er 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Er]

theorem er_ok (r : ℝ) : Ok (Er r) := by
  refine ⟨fun h => ?_, fun i => ?_⟩
  · have := congrArg Matrix.det (er_mul r (-r))
    rw [Matrix.det_mul, h, add_neg_cancel, er_zero, det_one, zero_mul] at this
    exact zero_ne_one this
  · fin_cases i
    exacts [rfl, rfl, rfl, rfl, rfl]

/-- the multiplication by a quaternion -/
def Lq (q : Fin 4 → ℝ) : M4 := !![q 0, -q 1, -q 2, -q 3; q 1, q 0, -q 3, q 2; q 2, q 3, q 0, -q 1; q 3, -q 2, q 1, q 0]

def nq4 (q : Fin 4 → ℝ) : ℝ := q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3

theorem nq4_ne {q : Fin 4 → ℝ} (h : q ≠ 0) : nq4 q ≠ 0 := fun e => h (funext fun i => by
  unfold nq4 at e
  have h0 := mul_self_nonneg (q 0); have h1 := mul_self_nonneg (q 1); have h2 := mul_self_nonneg (q 2); have h3 := mul_self_nonneg (q 3)
  have a0 : q 0 = 0 := mul_self_eq_zero.1 (by linarith)
  have a1 : q 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have a2 : q 2 = 0 := mul_self_eq_zero.1 (by linarith)
  have a3 : q 3 = 0 := mul_self_eq_zero.1 (by linarith)
  fin_cases i
  exacts [a0, a1, a2, a3])

theorem lq_l (q : Fin 4 → ℝ) : (Lq q)ᵀ * Lq q = nq4 q • (1 : M4) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lq, nq4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem lq_r (q : Fin 4 → ℝ) : Lq q * (Lq q)ᵀ = nq4 q • (1 : M4) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lq, nq4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem lq_det {q : Fin 4 → ℝ} (h : q ≠ 0) : (Lq q).det ≠ 0 := fun e => by
  have := congrArg Matrix.det (lq_l q)
  rw [Matrix.det_mul, e, mul_zero, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ (nq4_ne h) this.symm

/-- the matrix with the first column v that goes with N -/
noncomputable def Qm (v : Fin 4 → ℝ) (N : M4) : M4 := (nq4 fun a => N a 0)⁻¹ • (Lq v * ((Lq fun a => N a 0)ᵀ * N))

theorem qm_col {v : Fin 4 → ℝ} {N : M4} (h : (fun a => N a 0) ≠ 0) (a : Fin 4) : Qm v N a 0 = v a := by
  have e : ∀ b, ((Lq fun a => N a 0)ᵀ * N) b 0 = nq4 (fun a => N a 0) * (1 : M4) b 0 := fun b => by
    have := congrFun (congrFun (lq_l fun a => N a 0) b) 0
    rw [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    fin_cases k <;> rfl
  have h0 := nq4_ne h
  rw [Qm, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, e, e, e, e, smul_eq_mul]
  have l : Lq v a 0 = v a := by fin_cases a <;> rfl
  rw [l, one_apply_eq, one_apply_ne (by decide), one_apply_ne (by decide), one_apply_ne (by decide)]
  field_simp; ring

theorem qm_self {N : M4} (h : (fun a => N a 0) ≠ 0) : Qm (fun a => N a 0) N = N := by
  rw [Qm, ← Matrix.mul_assoc, lq_r, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (nq4_ne h), one_smul]

theorem qm_det {v : Fin 4 → ℝ} {N : M4} (hv : v ≠ 0) (h : (fun a => N a 0) ≠ 0) (hN : N.det ≠ 0) : (Qm v N).det ≠ 0 := by
  rw [Qm, det_smul, Matrix.det_mul, Matrix.det_mul, det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nq4_ne h))) (mul_ne_zero (lq_det hv) (mul_ne_zero (lq_det h) hN))

theorem col_ne {N : M4} (hN : N.det ≠ 0) : (fun a => N a 0) ≠ 0 := fun h => hN (det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i)

theorem lq_F {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {q : X → Fin 4 → ℝ} (h : ∀ a, (fun z => q z a) ∈ F) (i j : Fin 4) : (fun z => Lq (q z) i j) ∈ F := by
  have n := fun a => cls_neg hF (h a)
  fin_cases i <;> fin_cases j
  exacts [h 0, n 1, n 2, n 3, h 1, h 0, n 3, h 2, h 2, h 3, h 0, n 1, h 3, n 2, h 1, h 0]

theorem qm_F {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {v : X → Fin 4 → ℝ} {N : X → M4} (hv : ∀ a, (fun z => v z a) ∈ F) (hN : ∀ a b, (fun z => N z a b) ∈ F) (h : ∀ z, (fun a => N z a 0) ≠ 0) (i j : Fin 4) : (fun z => Qm (v z) (N z) i j) ∈ F := by
  have m := fun a => hF.mul _ (hN a 0) _ (hN a 0)
  have q : (fun z => nq4 fun a => N z a 0) ∈ F := hF.add _ (hF.add _ (hF.add _ (m 0) _ (m 1)) _ (m 2)) _ (m 3)
  have l1 := lq_F hF hv
  have l2 := lq_F hF (q := fun z a => N z a 0) fun a => hN a 0
  refine mem_congr (hF.mul _ (hF.inv _ q fun z => nq4_ne (h z)) _ (cls_sum hF Finset.univ (fun k z => Lq (v z) i k * ∑ k', Lq (fun a => N z a 0) k' k * N z k' j) fun k _ => hF.mul _ (l1 i k) _ (cls_sum hF Finset.univ (fun k' z => Lq (fun a => N z a 0) k' k * N z k' j) fun k' _ => hF.mul _ (l2 k' k) _ (hN k' j)))) fun z => ?_
  beta_reduce
  rw [Qm, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1

/-! ## 3. The theorem for a family of polytopes -/
theorem colM_mulVec (w : Fin 5 → EV 5) (a : Fin 5 → ℝ) : colM w *ᵥ a = ∑ k, a k • w k := by
  funext i
  rw [mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem colM_inj {w : Fin 5 → EV 5} (h : (colM w).det ≠ 0) {a b : Fin 5 → ℝ} (e : ∑ k, a k • w k = ∑ k, b k • w k) : a = b := by
  rw [← colM_mulVec, ← colM_mulVec] at e
  have := Matrix.eq_zero_of_mulVec_eq_zero h (v := a - b) (by rw [mulVec_sub, e, sub_self])
  exact sub_eq_zero.1 this

/-- the frame M_i of a corner -/
noncomputable def Mc {ι U : Type} (sg p : S → EV 5) (x : S → U → EV 5) (c : ι → S → EV 5) (ca cb cc cd : ι → U) (i : ι) (y : S) : Fin 4 → EV 5 :=
  ![c i y - p y, ht sg x (cb i) y - ht sg x (ca i) y, ht sg x (cc i) y - ht sg x (ca i) y, ht sg x (cd i) y - ht sg x (ca i) y]

section

set_option linter.unusedSectionVars false

variable {ι U : Type} [Fintype U] {sg p : S → EV 5} {x : S → U → EV 5} {x0 : U → EV 5} {F : ι → Set U} {c : ι → S → EV 5} {fl : ι → ℕ → Set U} {i0 : ι} {ca cb cc cd : ι → U}

/-- the two homotopies of one corner -/
theorem TD.two (hG : KCls G) (D : TD G sg p x x0 F c fl i0 (ca i0) (cb i0) (cc i0)) (cp : VF (bc G) p) (i : ι) (ha : ca i ∈ fl i 1) (hb : cb i ∈ fl i 2) (hb' : cb i ∉ fl i 1) (hc : cc i ∈ fl i 3) (hc' : cc i ∉ fl i 2) (hd : cd i ∈ fl i 4) (hd' : cd i ∉ fl i 3) :
    ∃ X Y : I × S → M5, (MF G X ∧ (∀ z, (X z).det ≠ 0) ∧ (∀ y, X (0, y) = colM (flw (x y) (fl i))) ∧ ∀ z a, X z a 4 = seg z.1 (bs (x z.2) (fl i 5)) (p z.2) a) ∧ (MF G Y ∧ (∀ z, (Y z).det ≠ 0) ∧ (∀ y, Y (0, y) = X (1, y)) ∧ (∀ z a, Y z a 4 = p z.2 a)) ∧
      ∀ y, Y (1, y) = colM ![c i y, ht sg x (cb i) y - ht sg x (ca i) y, ht sg x (cc i) y - ht sg x (ca i) y, ht sg x (cd i) y - ht sg x (ca i) y, p y] := by
  have ch := fun y => fl_chn D.hV (D.fF i) y
  have s12 : fl i 1 ⊆ fl i 2 := fl_sub (D.fF i) (by omega) (by omega)
  have s23 : fl i 2 ⊆ fl i 3 := fl_sub (D.fF i) (by omega) (by omega)
  have s34 : fl i 3 ⊆ fl i 4 := fl_sub (D.fF i) (by omega) (by omega)
  have kk : ∀ u y, ∃ k : ℝ, 0 < k ∧ ht sg x u y = k • x y u := fun u y => ⟨_, inv_pos.2 (D.sx y u), rfl⟩
  have pq : ∀ y n, (∀ v ∈ fl i 4, n ⬝ᵥ x y v = 0) → (∀ v, v ∉ fl i 4 → 0 < n ⬝ᵥ x y v) → 0 < n ⬝ᵥ p y := fun y n h1 h2 => by
    obtain ⟨u, -, hu⟩ := Set.exists_of_ssubset ((D.fF i).1 4 (by omega)).2.1
    exact D.pp y n (fun v => by by_cases h : v ∈ fl i 4; exacts [(h1 v h).ge, (h2 v h).le]) ⟨u, h2 u hu⟩
  obtain ⟨X, a1, a2, a3, a4, a5⟩ := corner_p hG.toHCls D.hx ch ha hb hb' hc hc' hd hd' (D.f0 i) (D.htc hG (ca i)) (D.htc hG (cb i)) (D.htc hG (cc i)) (D.htc hG (cd i)) cp (kk _) (kk _) (kk _) (kk _) pq
  obtain ⟨Y, b1, b2, b3, b4, b5⟩ := corner_c hG.toHCls (D.htc hG (ca i)) (D.htc hG (cb i)) (D.htc hG (cc i)) (D.htc hG (cd i)) cp (D.cc i) fun y => by
    obtain ⟨n1, p1, q1⟩ := vf_form (ch y 1 (by omega)).1
    obtain ⟨n2, p2, q2⟩ := vf_form (ch y 2 (by omega)).1
    obtain ⟨n3, p3, q3⟩ := vf_form (ch y 3 (by omega)).1
    obtain ⟨l, p4, q4⟩ := vf_form (ch y 4 (by omega)).1
    have z : ∀ {n : EV 5} {u : U}, n ⬝ᵥ x y u = 0 → n ⬝ᵥ ht sg x u y = 0 := fun h => (D.htz _ y).2 h
    have g : ∀ {n : EV 5} {u : U}, 0 < n ⬝ᵥ x y u → 0 < n ⬝ᵥ ht sg x u y := fun {n u} h => by unfold ht; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (D.sx y u)) h
    have st := fun u => D.hts u y
    refine ⟨n1, n2, n3, sg y, l, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, z (p4 _ (s34 (s23 (s12 ha)))), D.zc i y l fun u hu => p4 u (by rw [D.f4]; exact hu), pq y l p4 q4⟩
    · rw [dotProduct_sub, z (p1 _ ha), sub_zero]; exact g (q1 _ hb')
    · rw [dotProduct_sub, z (p2 _ hb), z (p2 _ (s12 ha)), sub_zero]
    · rw [dotProduct_sub, z (p2 _ (s12 ha)), sub_zero]; exact g (q2 _ hc')
    · rw [dotProduct_sub, z (p3 _ (s23 hb)), z (p3 _ (s23 (s12 ha))), sub_zero]
    · rw [dotProduct_sub, z (p3 _ hc), z (p3 _ (s23 (s12 ha))), sub_zero]
    · rw [dotProduct_sub, z (p3 _ (s23 (s12 ha))), sub_zero]; exact g (q3 _ hd')
    · rw [dotProduct_sub, st, st, sub_self]
    · rw [dotProduct_sub, st, st, sub_self]
    · rw [dotProduct_sub, st, st, sub_self]
    · rw [st]; exact one_pos
    · rw [D.sc]; exact one_pos
    · rw [dotProduct_sub, z (p4 _ (s34 (s23 hb))), z (p4 _ (s34 (s23 (s12 ha)))), sub_zero]
    · rw [dotProduct_sub, z (p4 _ (s34 hc)), z (p4 _ (s34 (s23 (s12 ha)))), sub_zero]
    · rw [dotProduct_sub, z (p4 _ hd), z (p4 _ (s34 (s23 (s12 ha)))), sub_zero]
  exact ⟨X, Y, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, fun y => (b3 y).trans (a5 y).symm, b4⟩, b5⟩

/-- **THE JOINT FRAME MAP IS NULL-HOMOTOPIC IN W_m, IN THE CLASS** -/
theorem TD.core [Fintype ι] [DecidableEq ι] (hG : KCls G) (D : TD G sg p x x0 F c fl i0 (ca i0) (cb i0) (cc i0)) (cp : VF (bc G) p) (sp : ∀ y, sg y ⬝ᵥ p y = 1)
    (hc : ∀ i, (ca i ∈ fl i 1 ∧ cb i ∈ fl i 2 ∧ cb i ∉ fl i 1) ∧ (cc i ∈ fl i 3 ∧ cc i ∉ fl i 2) ∧ cd i ∈ fl i 4 ∧ cd i ∉ fl i 3) :
    ∃ A : ι → S → M4, (∀ y i n, Mc sg p x c ca cb cc cd i y n = ∑ k, A i y k n • Mc sg p x c ca cb cc cd i0 y k) ∧ NullW i0 G A := by
  let M := Mc sg p x c ca cb cc cd
  choose X Y X' Y' Y1 using fun i => D.two hG cp (cd := cd) i (hc i).1.1 (hc i).1.2.1 (hc i).1.2.2 (hc i).2.1.1 (hc i).2.1.2 (hc i).2.2.1 (hc i).2.2.2
  let W : ι → S → M5 := fun i y => colM ![M i y 0, M i y 1, M i y 2, M i y 3, p y]
  have VW : ∀ i y, Y i (1, y) * Er (-1) = W i y := fun i y => by
    rw [Y1]
    refine Matrix.ext_col fun j => ?_
    funext a
    show (colM _ * _) a j = _
    rw [col_mul, Fin.sum_univ_five]
    fin_cases j
    · show (1 : ℝ) * c i y a + 0 * _ + 0 * _ + 0 * _ + -1 * p y a = c i y a - p y a; ring
    · show (0 : ℝ) * _ + 1 * _ + 0 * _ + 0 * _ + 0 * _ = _; rw [zero_mul, zero_mul, zero_mul, zero_mul, one_mul, zero_add, add_zero, add_zero, add_zero]; rfl
    · show (0 : ℝ) * _ + 0 * _ + 1 * _ + 0 * _ + 0 * _ = _; rw [zero_mul, zero_mul, zero_mul, zero_mul, one_mul, zero_add, zero_add, add_zero, add_zero]; rfl
    · show (0 : ℝ) * _ + 0 * _ + 0 * _ + 1 * _ + 0 * _ = _; rw [zero_mul, zero_mul, zero_mul, zero_mul, one_mul, zero_add, zero_add, zero_add, add_zero]; rfl
    · show (0 : ℝ) * _ + 0 * _ + 0 * _ + 0 * _ + 1 * _ = _; rw [zero_mul, zero_mul, zero_mul, zero_mul, one_mul, zero_add, zero_add, zero_add, zero_add]; rfl
  have W0 : ∀ i y, (W i y).det ≠ 0 := fun i y => by rw [← VW, Matrix.det_mul]; exact mul_ne_zero ((Y' i).2.1 _) (er_ok _).d
  -- uniqueness of coordinates
  have uni : ∀ y (a b : Fin 4 → ℝ) (r r' : ℝ), ∑ k, a k • M i0 y k + r • p y = ∑ k, b k • M i0 y k + r' • p y → a = b := fun y a b r r' e => by
    have := colM_inj (W0 i0 y) (a := ![a 0, a 1, a 2, a 3, r]) (b := ![b 0, b 1, b 2, b 3, r']) (by
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at e
      rw [Fin.sum_univ_five, Fin.sum_univ_five]; exact e)
    funext k; fin_cases k
    exacts [congrFun this 0, congrFun this 1, congrFun this 2, congrFun this 3]
  have sM : ∀ i y k, sg y ⬝ᵥ M i y k = 0 := fun i y k => by
    fin_cases k
    · show sg y ⬝ᵥ (c i y - p y) = 0; rw [dotProduct_sub, D.sc, sp, sub_self]
    · show sg y ⬝ᵥ (_ - _) = 0; rw [dotProduct_sub, D.hts, D.hts, sub_self]
    · show sg y ⬝ᵥ (_ - _) = 0; rw [dotProduct_sub, D.hts, D.hts, sub_self]
    · show sg y ⬝ᵥ (_ - _) = 0; rw [dotProduct_sub, D.hts, D.hts, sub_self]
  -- every vector of the hyperplane has coordinates
  have crd : ∀ y (z : EV 5), sg y ⬝ᵥ z = 0 → ∃ a : Fin 4 → ℝ, z = ∑ k, a k • M i0 y k := fun y z hz => by
    let w := (W i0 y)⁻¹ *ᵥ z
    have e : z = ∑ k, w k • (![M i0 y 0, M i0 y 1, M i0 y 2, M i0 y 3, p y] : Fin 5 → EV 5) k := by
      rw [← colM_mulVec]
      show _ = W i0 y *ᵥ ((W i0 y)⁻¹ *ᵥ _)
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (W0 i0 y)), one_mulVec]
    have e' : z = ∑ k : Fin 4, w k.castSucc • M i0 y k + w 4 • p y := by
      refine e.trans ?_
      rw [Fin.sum_univ_five, Fin.sum_univ_four]; rfl
    have w4 : w 4 = 0 := by
      have := congrArg (sg y ⬝ᵥ ·) e'
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, sM, sp, hz, smul_zero, mul_zero, Finset.sum_const_zero, smul_eq_mul] at this
      linarith
    exact ⟨_, by rw [w4, zero_smul, add_zero] at e'; exact e'⟩
  choose A' hA' using fun y i n => crd y (M i y n) (sM i y n)
  let A : ι → S → M4 := fun i y k n => A' y i n k
  have hA : ∀ y i n, M i y n = ∑ k, A i y k n • M i0 y k := hA'
  refine ⟨A, hA, ?_⟩
  have rel : ∀ i, Rel G (fun y => Y i0 (1, y)) fun y => Y i (1, y) := fun i => by
    have R0 : Rel G (fun y => X i0 (0, y)) fun y => X i (0, y) := by
      simp only [(X' _).2.2.1]; exact flags_rel hG.toHCls D.hx D.hV D.h0 D.hr (D.fF i0) (D.fF i)
    have R1 := move hG.toHCls (X' i0).1 (X' i).1 (X' i0).2.1 (X' i).2.1 (fun z a => by rw [(X' i).2.2.2, (X' i0).2.2.2, (D.fF i).2 5 le_rfl, (D.fF i0).2 5 le_rfl]) R0
    exact move hG.toHCls (Y' i0).1 (Y' i).1 (Y' i0).2.1 (Y' i).2.1 (fun z a => by rw [(Y' i).2.2.2, (Y' i0).2.2.2]) (by simpa only [(Y' _).2.2.1] using R1)
  -- the frames
  have fr : ∀ i, ∃ (N : I × S → M4) (K : M4), (∀ a b, (fun z => N z a b) ∈ G) ∧ (∀ z, (N z).det ≠ 0) ∧ (∀ y, N (0, y) = A i y) ∧ ∀ y, N (1, y) = K := fun i => by
    obtain ⟨C, ⟨H, k, h1, h2, h3, h4⟩, eC⟩ := rel i
    have cE : ∀ r : ℚ, MF G fun _ : I × S => Er (r : ℝ) := fun r a b => by
      have z := c0 hG.cls; have o := c1 hG.cls
      have e : (fun _ : I × S => (r : ℝ)) ∈ G := hG.cls.con (r : ℝ) (by simpa using (isAlgebraic_algebraMap (A := ℝ) r))
      fin_cases a <;> fin_cases b
      exacts [o, z, z, z, z, z, o, z, z, z, z, z, o, z, z, z, z, z, o, z, e, z, z, z, o]
    have cE1 : MF G fun _ : I × S => Er 1 := by simpa using cE 1
    have cE2 : MF G fun _ : I × S => Er (-1) := by simpa using cE (-1)
    refine ⟨fun z => bl (Er 1 * H z * Er (-1)), bl (Er 1 * diagonal k * Er (-1)), fun a b => (cE1.mul hG.cls h1).mul hG.cls cE2 a.castSucc b.castSucc, fun z => bl_det (((er_ok _).mul (h2 z)).mul (er_ok _)), fun y => ?_, fun y => by beta_reduce; rw [h4]⟩
    beta_reduce
    rw [h3]
    have e : W i y = W i0 y * (Er 1 * C y * Er (-1)) := by
      rw [← VW, ← VW, show Y i (1, y) = Y i0 (1, y) * C y from eC y]
      calc _ = Y i0 (1, y) * (Er (-1) * Er 1) * C y * Er (-1) := by rw [er_mul, neg_add_cancel, er_zero, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    ext a b
    refine congrFun (uni y (fun a => bl (Er 1 * C y * Er (-1)) a b) (fun a => A i y a b) ((Er 1 * C y * Er (-1)) 4 b.castSucc) 0 ?_) a
    have e1 : M i y b = ∑ k, (Er 1 * C y * Er (-1)) k b.castSucc • (![M i0 y 0, M i0 y 1, M i0 y 2, M i0 y 3, p y] : Fin 5 → EV 5) k := by
      funext t
      have := congrFun (congrFun e t) b.castSucc
      rw [show W i0 y = colM _ from rfl, col_mul] at this
      rw [Finset.sum_apply]
      refine Eq.trans ?_ this
      fin_cases b <;> rfl
    rw [zero_smul, add_zero]
    refine Eq.trans ?_ (hA y i b)
    refine Eq.trans ?_ e1.symm
    rw [Fin.sum_univ_five, Fin.sum_univ_four]; rfl
  choose N K n1 n2 n3 n4 using fr
  -- the points
  obtain ⟨s, H, h1, h2, h3, h4, h5⟩ := D.tokens hG
  let w : ι → I × S → Fin 5 → ℝ := fun i z => (W i0 z.2)⁻¹ *ᵥ (H i z - p z.2)
  let v : ι → I × S → Fin 4 → ℝ := fun i z a => w i z a.castSucc
  have hv : ∀ i z, H i z - p z.2 = ∑ k, v i z k • M i0 z.2 k := fun i z => by
    have e : H i z - p z.2 = ∑ k, w i z k • (![M i0 z.2 0, M i0 z.2 1, M i0 z.2 2, M i0 z.2 3, p z.2] : Fin 5 → EV 5) k := by
      rw [← colM_mulVec]
      show _ = W i0 z.2 *ᵥ ((W i0 z.2)⁻¹ *ᵥ _)
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (W0 i0 z.2)), one_mulVec]
    have e' : H i z - p z.2 = ∑ k, v i z k • M i0 z.2 k + w i z 4 • p z.2 := by
      refine e.trans ?_
      rw [Fin.sum_univ_five, Fin.sum_univ_four]; rfl
    have w4 : w i z 4 = 0 := by
      have sH : sg z.2 ⬝ᵥ H i z = 1 := (h2 z).s i
      have := congrArg (sg z.2 ⬝ᵥ ·) e'
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_sum, sM i0, sp, sH, smul_zero, mul_zero, Finset.sum_const_zero, smul_eq_mul] at this
      linarith
    rw [e', w4, zero_smul, add_zero]
  have uv : ∀ i z (a : Fin 4 → ℝ), H i z - p z.2 = ∑ k, a k • M i0 z.2 k → v i z = a := fun i z a e => uni z.2 _ _ 0 0 (by rw [zero_smul, add_zero, add_zero, ← hv, e])
  have v0 : ∀ i z, v i z ≠ 0 := fun i z e => (h2 z).n i (sub_eq_zero.1 (by rw [hv, e]; simp))
  have vm : ∀ i j, i ≠ j → ∀ z (t : ℝ), 0 < t → v i z ≠ t • v j z := fun i j ij z t t0 e => (h2 z).m i j ij t t0 (by
    rw [hv, hv, e, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]; rfl)
  have vi0 : ∀ z, v i0 z = fun a => (1 : M4) a 0 := fun z => uv i0 z _ (by
    rw [h3, Fin.sum_univ_four, one_apply_eq, one_apply_ne (by decide), one_apply_ne (by decide), one_apply_ne (by decide)]
    simp only [zero_smul, add_zero, one_smul]; rfl)
  have vs : ∀ i y, v i (0, y) = fun a => A i y a 0 := fun i y => uv i (0, y) _ (by rw [h4]; exact hA y i 0)
  have ve : ∀ i, i ≠ i0 → ∀ y, v i (1, y) = ![1, (s i : ℝ) / 2, (s i : ℝ) / 2, 0] := fun i hi y => uv i (1, y) _ (by
    rw [h5]; beta_reduce; rw [ite_eq_right hi, Fin.sum_univ_four]
    show c i0 y + (s i : ℝ) • dvv sg x (ca i0) (cb i0) (cc i0) y - p y = (1 : ℝ) • (c i0 y - p y) + ((s i : ℝ) / 2) • (ht sg x (cb i0) y - ht sg x (ca i0) y) + ((s i : ℝ) / 2) • (ht sg x (cc i0) y - ht sg x (ca i0) y) + (0 : ℝ) • _
    unfold dvv; module)
  have cW : MF (bc G) (W i0) := by
    have sb : ∀ {p q : S → EV 5}, VF (bc G) p → VF (bc G) q → VF (bc G) fun y => p y - q y := fun hp hq i => cls_sub hG.toHCls.bc (hp i) (hq i)
    refine mf_colM fun j => ?_
    fin_cases j
    exacts [sb (D.cc i0) cp, sb (D.htc hG _) (D.htc hG _), sb (D.htc hG _) (D.htc hG _), sb (D.htc hG _) (D.htc hG _), cp]
  have cW' : MF G fun z : I × S => W i0 z.2 := fun a b => cW a b
  have cv : ∀ i a, (fun z => v i z a) ∈ G := fun i a =>
    cls_dot hG.cls (fun k => cW'.inv hG.cls (fun z => W0 i0 z.2) a.castSucc k) fun k => cls_sub hG.cls (h1 i k) (cp k)
  -- the matrices
  let Q : ι → I × S → M4 := fun i z => if i = i0 then 1 else Qm (v i z) (N i z)
  have Q0 : ∀ z, Q i0 z = 1 := fun z => ite_eq_left rfl
  have Qi : ∀ i, i ≠ i0 → ∀ z, Q i z = Qm (v i z) (N i z) := fun i hi z => ite_eq_right hi
  have Qc : ∀ i z, (fun a => Q i z a 0) = v i z := fun i z => by
    by_cases q : i = i0
    · subst q; rw [Q0, vi0]
    · rw [Qi i q]; exact funext fun a => qm_col (col_ne (n2 i z)) a
  refine ⟨fun i => if i = i0 then 1 else Qm ![1, (s i : ℝ) / 2, (s i : ℝ) / 2, 0] (K i), fun i z => Q i (unitInterval.symm z.1, z.2), fun i a b => ?_, fun i z => ?_, fun z => Q0 _, fun z i j ij t t0 => ?_, fun i y => ?_, fun i y => ?_⟩
  · refine hG.sy (fun z => Q i z a b) ?_
    by_cases q : i = i0
    · subst q
      by_cases h : a = b
      · subst h; exact mem_congr (c1 hG.cls) fun z => by rw [Q0, one_apply_eq]
      · exact mem_congr (c0 hG.cls) fun z => by rw [Q0, one_apply_ne h]
    · exact mem_congr (qm_F hG.cls (cv i) (n1 i) (fun z => col_ne (n2 i z)) a b) fun z => by rw [Qi i q]
  · show (Q i _).det ≠ 0
    by_cases q : i = i0
    · subst q; rw [Q0, det_one]; exact one_ne_zero
    · rw [Qi i q]; exact qm_det (v0 i _) (col_ne (n2 i _)) (n2 i _)
  · rw [Qc, Qc]; exact vm i j ij _ t t0
  · show Q i (unitInterval.symm 0, y) = _
    rw [unitInterval.symm_zero]
    by_cases q : i = i0
    · subst q; rw [Q0]; exact (ite_eq_left rfl).symm
    · rw [Qi i q, ve i q, n4]; exact (ite_eq_right q).symm
  · show Q i (unitInterval.symm 1, y) = _
    rw [unitInterval.symm_one]
    by_cases q : i = i0
    · subst q; rw [Q0]
      ext a b
      refine congrFun (uni y (fun a => (1 : M4) a b) (fun a => A i y a b) 0 0 ?_) a
      rw [zero_smul, add_zero, add_zero]
      refine Eq.trans ?_ (hA y i b)
      rw [Finset.sum_eq_single b (fun k _ hk => by rw [one_apply_ne hk, zero_smul]) (fun h => absurd (Finset.mem_univ b) h), one_apply_eq, one_smul]
    · rw [Qi i q, vs, n3]; exact qm_self (by have := col_ne (n2 i (0, y)); rwa [n3] at this)

end

end PT4.Jk

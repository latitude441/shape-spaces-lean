/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.ClassFlags
public import Library.TwoFacetsJoint.FrameMapDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Frames of a corner, and from GL_4 to GL_3, in a class of functions.

(1) All columns move on segments. Let n_i be a form that is 0 on f_i and positive on the other vectors. At each time n_i is 0 on the columns j < i, because these lie in the span of f_i, and positive on the column i: n_i(p_a) = 0 for i > 0, and n_i of the new vector p_b, p_c, p_d, p' is positive. So the table of the n_i on the columns is triangular with a diagonal without zero.
(2) For a matrix C with last column e_4 the upper left 4x4 block has independent columns u, w_1, w_2, w_3. Read them as quaternions. The vectors Im(u* w_j) are independent: if the combination z of the w_j has Im(u* z) = 0, then z is a real multiple of u (`qn_zero`). So R(C) = -(Im(u* w_j))_j is an invertible 3x3 matrix, a polynomial in the entries of C. R(Dm M) = M, and R of a constant matrix is constant. Put t -> 1 - t.

Notes on the statements. S is any type, no topology is used. No cited theorem.

=== STATEMENTS
* corner_side, null_gl3, Dm : Frames of a corner, and from GL_4 to GL_3, in a class of functions.
-/

/-! # Two facets joint: gl flags

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jk

export PT4.Jo (M5)

end PT4.Jk

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.GConv (Vf)

open PT4.Jc (FunCls)

open PT4.Jl (mem_congr cls_sum cls_neg cls_sub cls_dot)

open PT4.Jo (M5 Ok colM tri bs vf_form bs_zero bs_pos Chn flw col_mul conv_pos seg dot_seg seg_zero seg_one qn qn_zero)

open PT4.Jf (M3 NullG)

open PT4.Dm PT4.Fp

variable {S : Type} {G : Set (I × S → ℝ)}

variable {V : Type} [Fintype V] {x : S → V → EV 5}

theorem corner_side (hG : HCls G) (hx : ∀ v, VF (bc G) fun y => x y v) {f : ℕ → Set V} (hf : ∀ y, Chn (x y) f) {a b c d u : V} (ha : a ∈ f 1) (hb : b ∈ f 2) (hb' : b ∉ f 1) (hc : c ∈ f 3) (hc' : c ∉ f 2) (hd : d ∈ f 4) (hd' : d ∉ f 3) (hu : u ∉ f 4)
    (h0 : f 0 = ∅) {pa pb pc pd pu : S → EV 5} (ca : VF (bc G) pa) (cb : VF (bc G) pb) (cc : VF (bc G) pc) (cd : VF (bc G) pd) (cu : VF (bc G) pu)
    (ka : ∀ y, ∃ k : ℝ, 0 < k ∧ pa y = k • x y a) (kb : ∀ y, ∃ k : ℝ, 0 < k ∧ pb y = k • x y b) (kc : ∀ y, ∃ k : ℝ, 0 < k ∧ pc y = k • x y c) (kd : ∀ y, ∃ k : ℝ, 0 < k ∧ pd y = k • x y d) (ku : ∀ y, ∃ k : ℝ, 0 < k ∧ pu y = k • x y u) :
    ∃ U : I × S → M5, MF G U ∧ (∀ z, (U z).det ≠ 0) ∧ (∀ y, U (0, y) = colM (flw (x y) f)) ∧ (∀ z i, U z i 4 = seg z.1 (bs (x z.2) (f 5)) (pa z.2 + pu z.2) i) ∧
      ∀ y, U (1, y) = colM ![pa y, pb y - pa y, pc y - pa y, pd y - pa y, pa y + pu y] := by
  have cB : ∀ Z, VF (bc G) fun y => bs (x y) Z := vf_bs hG.bc hx
  have sb : ∀ {p q : S → EV 5}, VF (bc G) p → VF (bc G) q → VF (bc G) fun y => p y - q y := fun hp hq i => cls_sub hG.bc (hp i) (hq i)
  have csum : VF (bc G) fun y => pa y + pu y := fun i => hG.bc.add _ (ca i) _ (cu i)
  let U : I × S → M5 := fun z => colM ![seg z.1 (bs (x z.2) (f 1)) (pa z.2), seg z.1 (bs (x z.2) (f 2)) (pb z.2 - pa z.2), seg z.1 (bs (x z.2) (f 3)) (pc z.2 - pa z.2), seg z.1 (bs (x z.2) (f 4)) (pd z.2 - pa z.2), seg z.1 (bs (x z.2) (f 5)) (pa z.2 + pu z.2)]
  refine ⟨U, mf_colM fun j => ?_, fun z => ?_, fun y => ?_, fun z i => rfl, fun y => ?_⟩
  · fin_cases j
    exacts [vf_seg hG (cB (f 1)) ca, vf_seg hG (cB (f 2)) (sb cb ca), vf_seg hG (cB (f 3)) (sb cc ca), vf_seg hG (cB (f 4)) (sb cd ca), vf_seg hG (cB (f 5)) csum]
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
    let w : Fin 5 → EV 5 := ![seg t (bs (x y) (f 1)) (pa y), seg t (bs (x y) (f 2)) (pb y - pa y), seg t (bs (x y) (f 3)) (pc y - pa y), seg t (bs (x y) (f 4)) (pd y - pa y), seg t (bs (x y) (f 5)) (pa y + pu y)]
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
      | 4 => show m 4 ⬝ᵥ seg t (bs (x y) (f 5)) (pa y + pu y) ≠ 0; rw [dot_seg, dotProduct_add, za 4 (by decide), zero_add]; exact (conv_pos t (ps 4) (p1 (ku y) 4 hu)).ne'
  · show colM _ = colM _
    congr 1; funext j
    fin_cases j <;> exact seg_zero _ _
  · show colM _ = colM _
    congr 1; funext j
    fin_cases j <;> exact seg_one _ _

/-! ## 2. From GL_4 to GL_3 -/
/-- the matrix between the two end frames -/
def Dm (M : M3) : M5 := !![-1, 0, 0, 0, 0; 0, M 0 0, M 0 1, M 0 2, 0; 0, M 1 0, M 1 1, M 1 2, 0; 0, M 2 0, M 2 1, M 2 2, 0; 1, 0, 0, 0, 1]

def u4 (C : M5) : Fin 4 → ℝ := ![C 0 0, C 1 0, C 2 0, C 3 0]

def w4 (C : M5) (j : Fin 3) : Fin 4 → ℝ := ![C 0 j.succ.castSucc, C 1 j.succ.castSucc, C 2 j.succ.castSucc, C 3 j.succ.castSucc]

/-- the 3x3 matrix of a 5x5 matrix -/
def R3 (C : M5) : M3 := fun i j => -qn (u4 C) (w4 C j) i

theorem r3_det {C : M5} (h : Ok C) : (R3 C).det ≠ 0 := by
  intro q
  obtain ⟨c, c0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  set u := u4 C with hu
  set z : Fin 4 → ℝ := fun i => c 0 * w4 C 0 i + c 1 * w4 C 1 i + c 2 * w4 C 2 i with hz
  have e : qn u z = 0 := by
    have r := fun i => congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, R3, Pi.zero_apply] at r
    have r0 := r 0; have r1 := r 1; have r2 := r 2
    simp only [qn, cons_val_zero, cons_val_one, cons_val] at r0 r1 r2
    funext i
    fin_cases i
    · show u 0 * z 1 - u 1 * z 0 - u 2 * z 3 + u 3 * z 2 = 0; simp only [hz]; linear_combination -r0
    · show u 0 * z 2 - u 2 * z 0 - u 3 * z 1 + u 1 * z 3 = 0; simp only [hz]; linear_combination -r1
    · show u 0 * z 3 - u 3 * z 0 - u 1 * z 2 + u 2 * z 1 = 0; simp only [hz]; linear_combination -r2
  have k := qn_zero e
  set N := u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 with hN
  set s := u 0 * z 0 + u 1 * z 1 + u 2 * z 2 + u 3 * z 3
  have l0 : C 0 4 = 0 := h.c 0
  have l1 : C 1 4 = 0 := h.c 1
  have l2 : C 2 4 = 0 := h.c 2
  have l3 : C 3 4 = 0 := h.c 3
  have l4 : C 4 4 = 1 := h.c 4
  -- a kernel vector of the block gives one of C
  have ker : ∀ a b0 b1 b2 : ℝ, (∀ i, a * u i + b0 * w4 C 0 i + b1 * w4 C 1 i + b2 * w4 C 2 i = 0) → a = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := fun a b0 b1 b2 g => by
    have g0 : a * C 0 0 + b0 * C 0 1 + b1 * C 0 2 + b2 * C 0 3 = 0 := g 0
    have g1 : a * C 1 0 + b0 * C 1 1 + b1 * C 1 2 + b2 * C 1 3 = 0 := g 1
    have g2 : a * C 2 0 + b0 * C 2 1 + b1 * C 2 2 + b2 * C 2 3 = 0 := g 2
    have g3 : a * C 3 0 + b0 * C 3 1 + b1 * C 3 2 + b2 * C 3 3 = 0 := g 3
    have v := Matrix.eq_zero_of_mulVec_eq_zero h.d (v := ![a, b0, b1, b2, -(a * C 4 0 + b0 * C 4 1 + b1 * C 4 2 + b2 * C 4 3)]) (by
      funext i
      rw [mulVec, dotProduct, Fin.sum_univ_five]
      fin_cases i
      · show C 0 0 * a + C 0 1 * b0 + C 0 2 * b1 + C 0 3 * b2 + C 0 4 * _ = 0; rw [l0]; linear_combination g0
      · show C 1 0 * a + C 1 1 * b0 + C 1 2 * b1 + C 1 3 * b2 + C 1 4 * _ = 0; rw [l1]; linear_combination g1
      · show C 2 0 * a + C 2 1 * b0 + C 2 2 * b1 + C 2 3 * b2 + C 2 4 * _ = 0; rw [l2]; linear_combination g2
      · show C 3 0 * a + C 3 1 * b0 + C 3 2 * b1 + C 3 3 * b2 + C 3 4 * _ = 0; rw [l3]; linear_combination g3
      · show C 4 0 * a + C 4 1 * b0 + C 4 2 * b1 + C 4 3 * b2 + C 4 4 * -(a * C 4 0 + b0 * C 4 1 + b1 * C 4 2 + b2 * C 4 3) = 0; rw [l4]; ring)
    exact ⟨congrFun v 0, congrFun v 1, congrFun v 2, congrFun v 3⟩
  have N0 : N ≠ 0 := fun n => by
    have a0 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
    have a1 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
    have a2 : u 2 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
    have a3 : u 3 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
    refine one_ne_zero (ker 1 0 0 0 fun i => ?_).1
    fin_cases i
    · show 1 * u 0 + _ + _ + _ = 0; rw [a0]; ring
    · show 1 * u 1 + _ + _ + _ = 0; rw [a1]; ring
    · show 1 * u 2 + _ + _ + _ = 0; rw [a2]; ring
    · show 1 * u 3 + _ + _ + _ = 0; rw [a3]; ring
  obtain ⟨-, d0, d1, d2⟩ := ker (-s) (N * c 0) (N * c 1) (N * c 2) fun i => by have := k i; simp only [hz] at this; linear_combination this
  refine c0 (funext fun i => ?_)
  fin_cases i
  exacts [(mul_eq_zero.1 d0).resolve_left N0, (mul_eq_zero.1 d1).resolve_left N0, (mul_eq_zero.1 d2).resolve_left N0]

theorem r3_dm (M : M3) : R3 (Dm M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R3, qn, u4, w4, Dm]

theorem r3_F {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {H : X → M5} (e : MF F H) (i j : Fin 3) : (fun z => R3 (H z) i j) ∈ F := by
  have m : ∀ {f g : X → ℝ}, f ∈ F → g ∈ F → (fun x => f x * g x) ∈ F := fun hf hg => hF.mul _ hf _ hg
  have p : ∀ {f g : X → ℝ}, f ∈ F → g ∈ F → (fun x => f x + g x) ∈ F := fun hf hg => hF.add _ hf _ hg
  have s : ∀ {f g : X → ℝ}, f ∈ F → g ∈ F → (fun x => f x - g x) ∈ F := fun hf hg => cls_sub hF hf hg
  have a : VF F fun z => u4 (H z) := vf4 (e _ _) (e _ _) (e _ _) (e _ _)
  have b : VF F fun z => w4 (H z) j := vf4 (e _ _) (e _ _) (e _ _) (e _ _)
  refine cls_neg hF (f := fun z => qn (u4 (H z)) (w4 (H z) j) i) ?_
  exact vf3 (p (s (s (m (a 0) (b 1)) (m (a 1) (b 0))) (m (a 2) (b 3))) (m (a 3) (b 2))) (p (s (s (m (a 0) (b 2)) (m (a 2) (b 0))) (m (a 3) (b 1))) (m (a 1) (b 3)))
      (p (s (s (m (a 0) (b 3)) (m (a 3) (b 0))) (m (a 1) (b 2))) (m (a 2) (b 1))) i

/-- **from GL_4 to GL_3** -/
theorem null_gl3 (hG : HCls G) {M : S → M3} (h : Nl G fun y => Dm (M y)) : NullG G M := by
  obtain ⟨H, k, h1, h2, h3, h4⟩ := h
  refine ⟨R3 (diagonal k), fun z => R3 (H (unitInterval.symm z.1, z.2)), fun i j => r3_F hG.cls (hG.mfs h1) i j, fun z => r3_det (h2 _), fun y => ?_, fun y => ?_⟩
  · show R3 (H (unitInterval.symm 0, y)) = _; rw [unitInterval.symm_zero, h4]
  · show R3 (H (unitInterval.symm 1, y)) = _; rw [unitInterval.symm_one, h3, r3_dm]

end PT4.Jk

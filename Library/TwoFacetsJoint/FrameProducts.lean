/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.CornerExists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`EProd F M`: M is a finite product of constant invertible matrices with algebraic entries, positive diagonal matrices and matrices 1 + f E_ij, all in the class F. `cfr h x a b c d`: the frame of a corner, the three edge vectors at a in the plane h = 0.

The frame form of lemma 5.7.
Let p, q_i = p + beta_i be vectors of height 1. beta_j -> beta_j + f beta_i is q_j -> q_j + f (q_i - p): add g q_i, then e p, then -e q_i, then -g p, where g = f^2 + 1, e = g - f; all heights stay positive. A positive factor t of beta_j: multiply q_j by t, add p, add -t p. An exchange of two columns is a change of names. A sign: an exchange and three steps 1 + c E_ij. A constant matrix: Gauss elimination over the field of the real algebraic numbers. The point p moves by a translation.

Notes on the statements. `cor_ex` gives a corner at each vertex of each facet. That each null-homotopic map is such a product (Lemma 13) is not in this file. No cited theorem.

=== STATEMENTS
* EProd, cfr, mov_prod, slab_frame : The frame form of lemma 5.7. `EProd F M`: M is a finite product of constant invertible matrices with algebraic entries, positive diagonal matrices and matrices 1 + f E_ij, all in the class F. `cfr h x a b c d`: the frame of a corner, the three edge vectors at a in the plane h = 0.
* mov_vec : One vector of height 1 moves along the difference of two others
-/

/-! # Two facets joint: frame products

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc

variable {S : Type} {F : Set (S → ℝ)}

/-- finite products of constant invertible matrices with algebraic entries, positive diagonal matrices and matrices 1 + f E_ij, i not j, in the class -/
inductive EProd (F : Set (S → ℝ)) : (S → Matrix (Fin 3) (Fin 3) ℝ) → Prop
  | one : EProd F fun _ => 1
  | con {M} (K : Matrix (Fin 3) (Fin 3) ℝ) (ka : ∀ i j, IsAlgebraic ℚ (K i j)) (kd : K.det ≠ 0) : EProd F M → EProd F fun y => M y * K
  | dia {M} (t : S → Fin 3 → ℝ) (tr : ∀ i, (fun y => t y i) ∈ F) (t0 : ∀ y i, 0 < t y i) : EProd F M → EProd F fun y => M y * diagonal (t y)
  | ele {M} (i j : Fin 3) (ij : i ≠ j) (f : S → ℝ) (fr : f ∈ F) : EProd F M → EProd F fun y => M y * transvection i j (f y)

/-- the vectors beta M (M acts on the columns) -/
def bm (β : S → Fin 3 → EV 4) (M : S → Matrix (Fin 3) (Fin 3) ℝ) : S → Fin 3 → EV 4 := fun y j => ∑ i, M y i j • β y i

/-- the simplex p, p + beta_1, p + beta_2, p + beta_3 -/
def fr (p : S → EV 4) (β : S → Fin 3 → EV 4) : S → Fin 4 → EV 4 := fun y => Fin.cons (p y) fun i => p y + β y i

theorem bm_mul (β : S → Fin 3 → EV 4) (M K : S → Matrix (Fin 3) (Fin 3) ℝ) : bm (bm β M) K = bm β fun y => M y * K y := by
  funext y j
  simp only [bm, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem bm_one (β : S → Fin 3 → EV 4) : bm β (fun _ => 1) = β := by
  funext y j; simp [bm, Matrix.one_apply, ite_smul]

theorem bm_tv (β : S → Fin 3 → EV 4) {i j : Fin 3} (ij : i ≠ j) (f : S → ℝ) (y a) : bm β (fun y => transvection i j (f y)) y a = β y a + if a = j then f y • β y i else 0 := by
  simp only [bm, transvection, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  · simp [Matrix.one_apply, ite_smul]
  · by_cases q : a = j
    · subst q; simp [Matrix.single_apply, ite_smul]
    · simp [Matrix.single_apply, q, Ne.symm q]

theorem bm_di (β : S → Fin 3 → EV 4) (t : S → Fin 3 → ℝ) (y a) : bm β (fun y => diagonal (t y)) y a = t y a • β y a := by
  simp [bm, Matrix.diagonal_apply, ite_smul]

section mv

variable (hF : FunCls F) {h : S → EV 4} {T : S → Fin 4 → EV 4} {p : S → EV 4} (hp : ∀ y, h y ⬝ᵥ p y = 1)

include hF hp

theorem hfr {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (y k) : h y ⬝ᵥ fr p β y k = 1 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · exact hp y
  · show h y ⬝ᵥ (p y + β y i) = 1; rw [dotProduct_add, hp, hb, add_zero]

/-- one vector of height 1 moves along the difference of two others -/
theorem mov_vec {U : S → Fin 4 → EV 4} (hU : ∀ y k, h y ⬝ᵥ U y k = 1) (m : Mov F h T U) {k i j : Fin 4} (ki : k ≠ i) (kj : k ≠ j) {f : S → ℝ} (fr : f ∈ F) :
    Mov F h T fun y a => if a = k then U y k + f y • (U y i - U y j) else U y a := by
  let g : S → ℝ := fun y => f y * f y + 1
  let e : S → ℝ := fun y => g y - f y
  have gr : g ∈ F := hF.add _ (hF.mul _ fr _ fr) _ (cls_one hF)
  have er : e ∈ F := cls_sub hF gr fr
  have g0 : ∀ y, 0 < g y := fun y => by have := mul_self_nonneg (f y); show 0 < _ + 1; linarith
  have e0 : ∀ y, 0 < e y := fun y => by show 0 < f y * f y + 1 - f y; nlinarith [sq_nonneg (f y - 1 / 2)]
  let one : (S → ℝ) → S → Fin 4 → ℝ := fun c y a => if a = k then c y else 0
  have oner : ∀ {c : S → ℝ}, c ∈ F → ∀ a, (fun y => one c y a) ∈ F := fun {c} hc a => by
    by_cases q : a = k
    · simpa [one, q] using hc
    · simpa [one, q] using cls_zero hF
  -- one step
  have st : ∀ {c d : S → ℝ} {v : S → EV 4} (r : Fin 4), k ≠ r → d ∈ F → (∀ y, h y ⬝ᵥ v y = c y) → (∀ y, 0 < c y + d y) →
      Mov F h T (fun y a => if a = k then v y else U y a) → Mov F h T fun y a => if a = k then v y + d y • U y r else U y a := fun {c d v} r kr dr hv cd m => by
    have key : tadd (fun y a => if a = k then v y else U y a) r (one d) = fun y a => if a = k then v y + d y • U y r else U y a := by
      funext y a
      by_cases q : a = r
      · subst q; simp [tadd, kr.symm]
      · by_cases q' : a = k
        · subst q'; simp [tadd, one, kr, kr.symm]
        · simp [tadd, one, q, q']
    rw [← key]
    refine Mov.add r _ (oner dr) (fun y a => ?_) m
    rw [key]; simp only
    split_ifs with q
    · rw [dotProduct_add, dotProduct_smul, hv, hU, smul_eq_mul, mul_one]; exact cd y
    · rw [hU]; exact one_pos
  have m0 : Mov F h T fun y a => if a = k then U y k else U y a := by
    convert m using 1; funext y a; split_ifs with q
    · rw [q]
    · rfl
  have m1 := st (c := fun _ => 1) (d := g) i ki gr (fun y => hU y k) (fun y => by linarith [g0 y]) m0
  have m2 := st (c := fun y => 1 + g y) (d := e) j kj er (fun y => by rw [dotProduct_add, dotProduct_smul, hU, hU, smul_eq_mul, mul_one]) (fun y => by linarith [g0 y, e0 y]) m1
  have m3 := st (c := fun y => 1 + g y + e y) (d := fun y => -e y) i ki (cls_neg hF er) (fun y => by simp only [dotProduct_add, dotProduct_smul, hU, smul_eq_mul, mul_one]) (fun y => by linarith [g0 y]) m2
  have m4 := st (c := fun y => 1 + g y + e y - e y) (d := fun y => -g y) j kj (cls_neg hF gr) (fun y => by simp only [dotProduct_add, dotProduct_smul, hU, smul_eq_mul, mul_one]; ring) (fun y => by linarith) m3
  convert m4 using 1
  funext y a; split_ifs
  · have : f y = g y - e y := by simp only [e]; ring
    rw [this]; module
  · rfl

theorem mov_ele {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (fr p β)) {i j : Fin 3} (ij : i ≠ j) {f : S → ℝ} (hf : f ∈ F) : Mov F h T (fr p (bm β fun y => transvection i j (f y))) := by
  have := mov_vec hF hp (hfr hF hp hb) m (k := j.succ) (i := i.succ) (j := 0) (fun q => ij (Fin.succ_injective _ q).symm) (Fin.succ_ne_zero j) hf
  convert this using 1
  funext y a
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [fr, (Fin.succ_ne_zero j).symm]
  · show p y + bm β _ y a = _
    rw [bm_tv β ij]
    by_cases q : a = j
    · subst q; simp [fr]; abel
    · have : a.succ ≠ j.succ := fun h => q (Fin.succ_injective _ h)
      simp [fr, q]

theorem mov_pdi {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (fr p β)) {t : S → Fin 3 → ℝ} (tr : ∀ i, (fun y => t y i) ∈ F) (t0 : ∀ y i, 0 < t y i) : Mov F h T (fr p (bm β fun y => diagonal (t y))) := by
  let k : S → Fin 4 → ℝ := fun y => Fin.cons 1 (t y)
  have kr : ∀ i, (fun y => k y i) ∈ F := fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [cls_one hF, tr j]
  have k0 : ∀ y i, 0 < k y i := fun y i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [one_pos, t0 y j]
  have m1 := Mov.scale k kr k0 m
  have h1 : ∀ y a, h y ⬝ᵥ (k y a • fr p β y a) = k y a := fun y a => by rw [dotProduct_smul, hfr hF hp hb, smul_eq_mul, mul_one]
  have k1 : ∀ y, k y 0 = 1 := fun y => rfl
  have m2 := Mov.add 0 (fun _ _ => 1) (fun _ => cls_one hF) (fun y a => by
    have := k0 y a
    simp only [tadd, eq_self_iff_true, ite_true]; split_ifs
    all_goals simp only [dotProduct_add, dotProduct_smul, hfr hF hp hb, smul_eq_mul, mul_one, one_mul, k1]
    all_goals linarith) m1
  have m3 := Mov.add 0 (fun y a => -k y a) (fun a => cls_neg hF (kr a)) (fun y a => by
    have := k0 y a
    simp only [tadd, eq_self_iff_true, ite_true]; split_ifs
    all_goals simp only [dotProduct_add, dotProduct_smul, hfr hF hp hb, smul_eq_mul, mul_one, one_mul, k1]
    all_goals linarith) m2
  convert m3 using 1
  funext y a
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [tadd, fr, k]
  · show p y + bm β _ y a = _
    rw [bm_di]
    simp only [tadd, ite_eq_right (Fin.succ_ne_zero a), ite_true, fr, k, Fin.cons_zero, Fin.cons_succ]
    module

theorem mov_prm {β : S → Fin 3 → EV 4} (m : Mov F h T (fr p β)) (σ : Equiv.Perm (Fin 3)) : Mov F h T (fr p fun y i => β y (σ i)) := by
  have := Mov.perm (Equiv.Perm.decomposeFin.symm (0, σ)) m
  convert this using 1
  funext y a
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [fr]
  · simp [fr]

theorem hbm {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (M : S → Matrix (Fin 3) (Fin 3) ℝ) (y i) : h y ⬝ᵥ bm β M y i = 0 := by
  unfold bm; rw [dotProduct_sum]; exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, hb, smul_zero]

/-- the sign of one vector -/
theorem mov_neg {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (fr p β)) (j : Fin 3) : Mov F h T (fr p fun y i => if i = j then -β y i else β y i) := by
  obtain ⟨i, ij⟩ : ∃ i, i ≠ j := exists_ne j
  have c1 : (fun _ : S => (1 : ℝ)) ∈ F := cls_one hF
  have c2 : (fun _ : S => (-1 : ℝ)) ∈ F := cls_neg hF c1
  have hs : ∀ y a, h y ⬝ᵥ (fun y a => β y (Equiv.swap i j a)) y a = 0 := fun y a => hb y _
  have m1 := mov_ele hF hp hs (mov_prm hF hp m (Equiv.swap i j)) (i := j) (j := i) ij.symm c1
  have m2 := mov_ele hF hp (hbm hF hp hs _) m1 (i := i) (j := j) ij c2
  have m3 := mov_ele hF hp (hbm hF hp (hbm hF hp hs _) _) m2 (i := j) (j := i) ij.symm c1
  convert m3 using 2
  funext y a
  simp only [bm_tv _ ij (fun _ => -1), bm_tv _ ij.symm (fun _ => 1)]
  by_cases q : a = j
  · subst q; simp [ij, ij.symm]
  · by_cases q' : a = i
    · subst q'; simp [ij, ij.symm]
    · simp [q, q', Equiv.swap_apply_of_ne_of_ne q' q]

theorem mov_dia {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (fr p β)) {D : Fin 3 → ℝ} (Da : ∀ i, IsAlgebraic ℚ (D i)) (D0 : ∀ i, D i ≠ 0) : Mov F h T (fr p (bm β fun _ => diagonal D)) := by
  have m1 := mov_pdi hF hp hb m (t := fun _ i => |D i|) (fun i => by
    rcases abs_choice (D i) with q | q <;> simp only [q]
    exacts [hF.con _ (Da i), hF.con _ (Da i).neg]) fun _ i => abs_pos.2 (D0 i)
  -- the signs, one after the other
  have one : ∀ {β : S → Fin 3 → EV 4}, (∀ y i, h y ⬝ᵥ β y i = 0) → Mov F h T (fr p β) → ∀ j, Mov F h T (fr p fun y i => if i = j ∧ D i < 0 then -β y i else β y i) := fun {β} hb m j => by
    by_cases q : D j < 0
    · convert mov_neg hF hp hb m j using 2
      funext y i
      by_cases r : i = j
      · subst r; simp [q]
      · simp [r]
    · convert m using 2
      funext y i
      by_cases r : i = j
      · subst r; simp [q]
      · simp [r]
  have h1 : ∀ {β : S → Fin 3 → EV 4}, (∀ y i, h y ⬝ᵥ β y i = 0) → ∀ (j : Fin 3) y i, h y ⬝ᵥ (fun y i => if i = j ∧ D i < 0 then -β y i else β y i) y i = 0 := fun {β} hb j y i => by
    simp only; split_ifs
    · rw [dotProduct_neg, hb, neg_zero]
    · exact hb y i
  have b1 := hbm hF hp hb fun _ => diagonal fun i => |D i|
  have m4 := one (h1 (h1 b1 0) 1) (one (h1 b1 0) (one b1 m1 0) 1) 2
  convert m4 using 2
  funext y i
  rw [bm_di β (fun _ => D), bm_di β (fun _ i => |D i|)]
  by_cases q : D i < 0
  · rw [abs_of_neg q]
    fin_cases i <;> simp at q <;> simp [q]
  · rw [abs_of_nonneg (not_lt.1 q)]; simp [q]

theorem mov_con {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (fr p β)) {K : Matrix (Fin 3) (Fin 3) ℝ} (ka : ∀ i j, IsAlgebraic ℚ (K i j)) (kd : K.det ≠ 0) : Mov F h T (fr p (bm β fun _ => K)) := by
  let A := algebraicClosure ℚ ℝ
  let K0 : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i j => ⟨K i j, (mem_algebraicClosure_iff.2 (ka i j))⟩
  let φ : A →+* ℝ := algebraMap A ℝ
  have hK : φ.mapMatrix K0 = K := by ext i j; rfl
  obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec K0
  have al : ∀ a : A, IsAlgebraic ℚ (φ a) := fun a => mem_algebraicClosure_iff.1 a.2
  have lst : ∀ (L : List (Matrix.TransvectionStruct (Fin 3) A)) {β : S → Fin 3 → EV 4}, (∀ y i, h y ⬝ᵥ β y i = 0) → Mov F h T (fr p β) → Mov F h T (fr p (bm β fun _ => φ.mapMatrix (L.map Matrix.TransvectionStruct.toMatrix).prod)) := by
    intro L
    induction L with
    | nil => intro β hb m; simp only [List.map_nil, List.prod_nil, map_one]; rw [bm_one]; exact m
    | cons t L ih =>
      intro β hb m
      have e : φ.mapMatrix t.toMatrix = transvection t.i t.j (φ t.c) := by
        ext i j; simp [Matrix.TransvectionStruct.toMatrix, transvection, Matrix.one_apply, Matrix.single_apply, apply_ite φ]
      have m1 := ih (hbm hF hp hb _) (mov_ele hF hp hb m t.hij (hF.con _ (al t.c)))
      rw [bm_mul] at m1
      simp only [List.map_cons, List.prod_cons, map_mul, e]
      exact m1
  have dn : ∀ i, φ (D i) ≠ 0 := fun i q => kd (by
    have q : D i = 0 := (map_eq_zero φ).1 q
    rw [← hK, ← RingHom.map_det, hD, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) q]; simp)
  have e : φ.mapMatrix (diagonal D) = diagonal fun i => φ (D i) := by ext i j; simp [Matrix.diagonal_apply, apply_ite φ]
  have m1 := lst L hb m
  have m2 := mov_dia hF hp (hbm hF hp hb _) m1 (fun i => al (D i)) dn
  have m3 := lst L' (hbm hF hp (hbm hF hp hb _) _) m2
  rw [bm_mul, bm_mul, ← e] at m3
  simp only [← map_mul] at m3
  first
    | rwa [← hD, hK] at m3
    | rwa [← Matrix.mul_assoc, ← hD, hK] at m3

/-- a finite product of the matrices is a finite product of moves -/
theorem mov_prod {β : S → Fin 3 → EV 4} (hb : ∀ y i, h y ⬝ᵥ β y i = 0) (m : Mov F h T (fr p β)) {M : S → Matrix (Fin 3) (Fin 3) ℝ} (e : EProd F M) : Mov F h T (fr p (bm β M)) := by
  induction e with
  | one => rw [bm_one]; exact m
  | con K ka kd _ ih => rw [← bm_mul]; exact mov_con hF hp (hbm hF hp hb _) ih ka kd
  | dia t tr t0 _ ih => rw [← bm_mul]; exact mov_pdi hF hp (hbm hF hp hb _) ih tr t0
  | ele i j ij f hf _ ih => rw [← bm_mul]; exact mov_ele hF hp (hbm hF hp hb _) ih ij hf

end mv

/-- the vector v/h(v) of height 1 -/
noncomputable def nrm (h v : EV 4) : EV 4 := (h ⬝ᵥ v)⁻¹ • v

/-- the frame of a corner: the three edge vectors in the plane h = 0 -/
noncomputable def cfr {V : Type} (h : S → EV 4) (x : S → V → EV 4) (a b c d : V) : S → Fin 3 → EV 4 := fun y => ![nrm (h y) (x y b) - nrm (h y) (x y a), nrm (h y) (x y c) - nrm (h y) (x y a), nrm (h y) (x y d) - nrm (h y) (x y a)]

theorem slab_frame (hF : FunCls F) {h : S → EV 4} (hh : CV F h)
    {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {l : S → Φ → EV 4} {Z : Φ → V → Prop} (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v)
    {V' Φ' : Type} [Fintype V'] [Fintype Φ'] {x' : S → V' → EV 4} {l' : S → Φ' → EV 4} {Z' : Φ' → V' → Prop} (P' : Fam F x' l' Z') (h0' : ∀ y v, 0 < h y ⬝ᵥ x' y v)
    {a b c d : V} {A B : Φ} (C : Cor Z a b c d A B) {a' b' c' d' : V'} {A' B' : Φ'} (C' : Cor Z' a' b' c' d' A' B')
    {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : EProd F M) (e : cfr h x' a' b' c' d' = bm (cfr h x a b c d) M) : Slab F h x x' := by
  refine slab_thm hF hh P h0 P' h0' C C' ?_
  have n1 : ∀ {v : EV 4} {y}, 0 < h y ⬝ᵥ v → h y ⬝ᵥ nrm (h y) v = 1 := fun {v y} hv => by unfold nrm; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hv.ne']
  let p : S → EV 4 := fun y => nrm (h y) (x y a)
  let p' : S → EV 4 := fun y => nrm (h y) (x' y a')
  have hp : ∀ y, h y ⬝ᵥ p y = 1 := fun y => n1 (h0 y a)
  have hp' : ∀ y, h y ⬝ᵥ p' y = 1 := fun y => n1 (h0' y a')
  have pr : CV F p := CV.smul hF (hF.inv _ (CV.dot hF hh (P.xr a)) fun y => (h0 y a).ne') (P.xr a)
  have pr' : CV F p' := CV.smul hF (hF.inv _ (CV.dot hF hh (P'.xr a')) fun y => (h0' y a').ne') (P'.xr a')
  have hb : ∀ y i, h y ⬝ᵥ cfr h x a b c d y i = 0 := fun y i => by
    fin_cases i <;> simp [cfr, dotProduct_sub, n1 (h0 y _)]
  let T : S → Fin 4 → EV 4 := fun y => ![x y a, x y b, x y c, x y d]
  let T' : S → Fin 4 → EV 4 := fun y => ![x' y a', x' y b', x' y c', x' y d']
  have Tr : ∀ i, (fun y => h y ⬝ᵥ T y i) ∈ F := fun i => by fin_cases i <;> exact CV.dot hF hh (P.xr _)
  have Tr' : ∀ i, (fun y => h y ⬝ᵥ T' y i) ∈ F := fun i => by fin_cases i <;> exact CV.dot hF hh (P'.xr _)
  have T0 : ∀ y i, 0 < h y ⬝ᵥ T y i := fun y i => by fin_cases i <;> exact h0 y _
  have T0' : ∀ y i, 0 < h y ⬝ᵥ T' y i := fun y i => by fin_cases i <;> exact h0' y _
  have m0 : Mov F h T (fr p (cfr h x a b c d)) := by
    convert Mov.scale (fun y i => (h y ⬝ᵥ T y i)⁻¹) (fun i => hF.inv _ (Tr i) fun y => (T0 y i).ne') (fun y i => inv_pos.2 (T0 y i)) (Mov.refl (F := F) (h := h) (T := T)) using 1
    funext y i
    fin_cases i
    · rfl
    · show nrm (h y) (x y a) + (nrm (h y) (x y b) - nrm (h y) (x y a)) = nrm (h y) (x y b); abel
    · show nrm (h y) (x y a) + (nrm (h y) (x y c) - nrm (h y) (x y a)) = nrm (h y) (x y c); abel
    · show nrm (h y) (x y a) + (nrm (h y) (x y d) - nrm (h y) (x y a)) = nrm (h y) (x y d); abel
  have m1 := mov_prod hF hp hb m0 hM
  rw [← e] at m1
  have hb' : ∀ y i, h y ⬝ᵥ cfr h x' a' b' c' d' y i = 0 := fun y i => by
    fin_cases i <;> simp [cfr, dotProduct_sub, n1 (h0' y _)]
  have m2 := Mov.tra (fun y => p' y - p y) (CV.sub hF pr' pr) (fun y => by rw [dotProduct_sub, hp, hp', sub_self]) m1
  have m3 := Mov.scale (fun y i => h y ⬝ᵥ T' y i) Tr' T0' m2
  convert m3 using 1
  funext y i
  have nn : ∀ v, 0 < h y ⬝ᵥ v → (h y ⬝ᵥ v) • nrm (h y) v = v := fun v hv => by unfold nrm; rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have a1 : fr p (cfr h x' a' b' c' d') y i + (p' y - p y) = nrm (h y) (T' y i) := by
    fin_cases i
    · show p y + (p' y - p y) = p' y; abel
    · show p y + (nrm (h y) (x' y b') - p' y) + (p' y - p y) = nrm (h y) (x' y b'); abel
    · show p y + (nrm (h y) (x' y c') - p' y) + (p' y - p y) = nrm (h y) (x' y c'); abel
    · show p y + (nrm (h y) (x' y d') - p' y) + (p' y - p y) = nrm (h y) (x' y d'); abel
  rw [hfr hF hp hb', one_smul, a1, nn _ (T0' y i)]

end PT4.Jl

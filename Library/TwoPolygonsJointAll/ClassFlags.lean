/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.ClassHomotopy
public import Library.TwoPolygonsJoint.EndFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The homotopies of the frames of flags, and from a flag to the frame of the text, in a class of functions.

That of the two files. The homotopies are segments (1 - t) u + t v of columns, so their entries are in G. The sign a = z/|z| is z (z z)^(-1/2). All facts on signs and determinants hold at one point (t, y) and are the same.

Notes on the statements. S is any type, no topology. The facts at one point (`step_neg`, `tri`, `chn_det`, `bs_zero`, `bs_pos`, `dot_seg`, `conv_pos`) are imported. No cited theorem.

=== STATEMENTS
* fl_chn, flags_rel : The homotopies of the frames of flags, and from a flag to the frame of the text, in a class of functions.
* step_rel : The statements of those files, with "all entries in G" (over [0,1] x S) and "all entries in bc G" (over S) in the place of "continuous".
-/

/-! # Two polygons joint all: class flags

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Au (Fl Adj flag_conn)

open PT4.Dm

open PT4.Jc (FunCls)

open PT4.Jl (mem_congr cls_sum cls_neg cls_sub cls_dot)

open PT4.Jo (M5 Ok colM tri bs dot_bs vf_form bs_zero bs_pos Chn flw chn_det col_mul step_neg conv_pos seg dot_seg seg_zero seg_one)

variable {V : Type} [Fintype V]

theorem vf_bs {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {x : X → V → EV 5} (h : ∀ v, VF F fun y => x y v) (Z : Set V) : VF F fun y => bs (x y) Z := fun i => by
  classical
  refine mem_congr (cls_sum hF Finset.univ (fun v y => if v ∈ Z then x y v i else 0) fun v _ => ?_) fun y => ?_
  · by_cases q : v ∈ Z
    · simp only [q, ite_true]; exact h v i
    · simp only [q, ite_false]; exact c0 hF
  · beta_reduce
    unfold bs
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases q : v ∈ Z
    · simp only [q, ite_true]
    · simp only [q, ite_false]; rfl

theorem mf_colM {X : Type} {F : Set (X → ℝ)} {w : X → Fin 5 → EV 5} (h : ∀ j, VF F fun y => w y j) : MF F fun y => colM (w y) := fun i j => h j i

variable {S : Type} {G : Set (I × S → ℝ)} {x : S → V → EV 5}

theorem vf_seg (hG : HCls G) {u v : S → EV 5} (hu : VF (bc G) u) (hv : VF (bc G) v) : VF G fun z : I × S => seg z.1 (u z.2) (v z.2) := fun i =>
  hG.cls.add _ (hG.cls.mul _ (cls_sub hG.cls (c1 hG.cls) hG.tm) _ (hu i)) _ (hG.cls.mul _ hG.tm _ (hv i))

/-- ONE STEP -/
theorem step_rel (hG : HCls G) (hx : ∀ v, VF (bc G) fun y => x y v) {f f' : ℕ → Set V} (h : ∀ y, Chn (x y) f) (h' : ∀ y, Chn (x y) f') {j : ℕ} (hj : j < 4) (e : ∀ k, k ≠ j + 1 → f' k = f k)
    (h3 : ¬ f' (j + 1) ⊆ f (j + 1)) (h4 : ¬ f (j + 1) ⊆ f' (j + 1)) : Rel G (fun y => colM (flw (x y) f)) fun y => colM (flw (x y) f') := by
  classical
  let j0 : Fin 5 := ⟨j, by omega⟩
  let U : S → M5 := fun y => colM (flw (x y) f)
  let U' : S → M5 := fun y => colM (flw (x y) f')
  have cU : MF (bc G) U := mf_colM fun _ => vf_bs hG.bc hx _
  have cU' : MF (bc G) U' := mf_colM fun _ => vf_bs hG.bc hx _
  have dU : ∀ y, IsUnit (U y).det := fun y => isUnit_iff_ne_zero.2 (chn_det (h y))
  let C : S → M5 := fun y => (U y)⁻¹ * U' y
  have cC : MF (bc G) C := (cU.inv hG.bc fun y => (dU y).ne_zero).mul hG.bc cU'
  have UC : ∀ y, U' y = U y * C y := fun y => by show _ = U y * ((U y)⁻¹ * U' y); rw [← Matrix.mul_assoc, mul_nonsing_inv _ (dU y), one_mul]
  let c : S → Fin 5 → ℝ := fun y i => C y i j0
  have col : ∀ y, C y = (1 : M5).updateCol j0 (c y) := fun y => by
    ext i k
    rw [updateCol_apply]
    split_ifs with q
    · rw [q]
    · have : ∀ l, U' y l k = U y l k := fun l => by
        show bs (x y) (f' (k.1 + 1)) l = bs (x y) (f (k.1 + 1)) l
        rw [e _ fun t => q (Fin.ext (by show k.1 = j; omega))]
      show ((U y)⁻¹ * U' y) i k = _
      rw [← nonsing_inv_mul _ (dU y), Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [this]
  have neg : ∀ y, c y j0 < 0 := fun y => by
    refine step_neg (h y) hj ((h' y) (j + 1) (by omega)).1 ?_ ?_ h3 h4 (c := c y) (funext fun i => ?_)
    · have := ((h' y) j (by omega)).2.1; rwa [e j (by omega)] at this
    · have := ((h' y) (j + 1) (by omega)).2.1; rwa [e (j + 1 + 1) (by omega)] at this
    · have := congrFun (congrFun (UC y) i) j0
      rw [col_mul] at this
      rw [Finset.sum_apply]; exact this
  let k : Fin 5 → ℝ := Function.update 1 j0 (-1)
  have dk : diagonal k = (1 : M5).updateCol j0 fun i => if i = j0 then -1 else 0 := by
    ext a b
    rw [updateCol_apply, diagonal_apply]
    by_cases q : b = j0
    · subst q
      by_cases p : a = j0
      · subst p; simp [k]
      · simp [p]
    · by_cases p : a = b
      · subst p; simp [k, q]
      · simp [p, q]
  let H : I × S → M5 := fun t => (1 : M5).updateCol j0 ((1 - (t.1 : ℝ)) • c t.2 + (t.1 : ℝ) • fun i => if i = j0 then -1 else 0)
  refine ⟨C, ⟨H, k, ?_, fun t => ⟨?_, fun i => ?_⟩, fun y => ?_, fun y => ?_⟩, UC⟩
  · intro i l
    by_cases q : l = j0
    · have e1 : (fun _ : I × S => if i = j0 then (-1 : ℝ) else 0) ∈ G := by
        by_cases p : i = j0
        · exact mem_congr (cls_neg hG.cls (c1 hG.cls)) fun _ => by rw [ite_eq_left p]
        · exact mem_congr (c0 hG.cls) fun _ => by rw [ite_eq_right p]
      have cc : (fun z : I × S => c z.2 i) ∈ G := cC i j0
      refine mem_congr (hG.cls.add _ (hG.cls.mul _ (cls_sub hG.cls (c1 hG.cls) hG.tm) _ cc) _ (hG.cls.mul _ hG.tm _ e1)) fun z => ?_
      show _ = (1 : M5).updateCol j0 _ i l
      rw [updateCol_apply, ite_eq_left q]; rfl
    · refine mem_congr (mf_one hG.cls i l) fun z => ?_
      show _ = (1 : M5).updateCol j0 _ i l
      rw [updateCol_apply, ite_eq_right q]
  · show ((1 : M5).updateCol j0 _).det ≠ 0
    rw [← cramer_apply, cramer_one]
    have a := neg t.2
    have t0 := t.1.2.1
    have t1 := t.1.2.2
    have : (1 - (t.1 : ℝ)) * c t.2 j0 + (t.1 : ℝ) * -1 < 0 := by
      rcases t1.eq_or_lt with q | q
      · rw [q]; norm_num
      · have := mul_neg_of_pos_of_neg (sub_pos.2 q) a
        linarith
    simpa using this.ne
  · show (1 : M5).updateCol j0 _ i 4 = _
    rw [updateCol_ne]
    intro q
    have := congrArg Fin.val q
    simp [j0] at this; omega
  · show (1 : M5).updateCol j0 _ = _
    rw [col y]; simp
  · show (1 : M5).updateCol j0 _ = _
    rw [dk]; simp

/-- a flag of a base polytope is a chain at each point -/
theorem fl_chn {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x0 : V → E} (hV : ∀ y Z, Vf (x y) Z ↔ Vf x0 Z) {f : ℕ → Set V} (h : Fl x0 5 f) (y : S) : Chn (x y) f :=
  fun i hi => ⟨(hV y _).2 (h.1 i hi).1, (h.1 i hi).2.1⟩

/-- TWO FLAGS -/
theorem flags_rel (hG : HCls G) (hx : ∀ v, VF (bc G) fun y => x y v) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x0 : V → E} (hV : ∀ y Z, Vf (x y) Z ↔ Vf x0 Z) (h0 : Vf x0 ∅) (hn : rk x0 Set.univ = 5) {f f' : ℕ → Set V} (h : Fl x0 5 f) (h' : Fl x0 5 f') :
    Rel G (fun y => colM (flw (x y) f)) fun y => colM (flw (x y) f') := by
  refine flag_conn h0 hn (fun g => Rel G (fun y => colM (flw (x y) f)) fun y => colM (flw (x y) g)) 5 le_rfl (fun j g g' _ hA hg => ?_) f f' h h' (fun i hi => by rw [h.2 i hi, h'.2 i hi]) (Rel.refl hG _)
  obtain ⟨p, q⟩ := hA.pos h0 hn
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have r1 := hA.1.rk_eq hn (show i + 1 ≤ 5 by omega)
  have r2 := hA.2.1.rk_eq hn (show i + 1 ≤ 5 by omega)
  refine hg.trans hG (step_rel hG hx (fl_chn hV hA.1) (fl_chn hV hA.2.1) (by omega) hA.2.2.1 (fun t => ?_) fun t => ?_)
  · have := face_rk_lt (hA.2.1.vf _) (lt_of_le_of_ne t hA.2.2.2); omega
  · have := face_rk_lt (hA.1.vf _) (lt_of_le_of_ne t (Ne.symm hA.2.2.2)); omega

end PT4.Jk

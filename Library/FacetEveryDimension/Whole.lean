/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.BaseDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
PART 8, ONE LATTICE OF THE WHOLE LIST (`whole : Whole`): the lists L s of the window depend on the class s.
A form phi /= 0 that is >= 0 on sides, caps, s_i, 1 - s_i is, up to a factor > 0, the value at a point (p,q;tau): p in the polygon A(s), q in B, tau in the cube (`nf`). By `cone_ind` it is enough to treat an extreme phi (its zeros span a hyperplane).
(A) (`inbox`) Let (p,q) be strictly under the two chords of the box and phi >= 0 on the whole list of s. Then phi is >= 0 on the window list of s and > 0 on the two chords. The hypothesis gives a form phi' for the window list of s' with the same zeros, so its point is also strictly under the chords. There all sides that are no sides of the box and all caps are > 0, for s and for s'. So phi' has the zeros of phi on the whole list.
(C) Else all of L s is > 0 at phi. The lattice lemma for the base gives (p',q') for s' with the zeros of (p,q) on sides and caps; take the same tau. If L s' is > 0 there, this is the form. Its four sides are 0 at (p',q'), so they are sides of the box; so t and c are strictly inside of the box, and (A) applies.

Notes on the statements. Only `grid`, `same`, `good`, `caps`, `bdc`, `bdr` of `MovFam` are used. No cited theorem.

=== STATEMENTS
* whole : If the windows of two members have the same face lattice and lie in the same place of the bases of one moving family, then the whole lists of the two members have the same face lattice: the statement `Whole` (`whole`).
* nf : NORMAL FORM: a form that is >= 0 on sides, caps, s_i, 1 - s_i is the value at a point, up to a factor
* rk_base : The zeros of an extreme form: tau is a corner and (p,q) is extreme for the base
* under : a point of the long polygon under the chord is a point of the polygon of the box, strictly under its closing side
* boxG : The box forms, with the box as a grid without caps
* inbox : (A) a point strictly under the two chords of the box
-/

/-! # Facet every dimension: whole

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dm

open PT4.Dim (Base F5 FF Ix TL_base pp qq)

open PT4.Dim.K (GoodK)

open PT4.Cls (Grid Same gvec PG sv T_A T_B Inc1 sv_reg sv_cl Rk norm_form cone_ind)

open PT4.Arith (Ell pt)

open PT4.Red (T)

open PT4.Fb (Emb bare)

theorem finite_Ix (n m : ℕ) [NeZero n] [NeZero m] (κ : Type) [Finite κ] (r : ℕ) (Λ : Type) [Finite Λ] : Finite (Ix n m κ r Λ) := by
  let e : (ZMod n ⊕ ZMod m ⊕ κ ⊕ Fin r ⊕ Fin r ⊕ Λ) → Ix n m κ r Λ := Sum.elim .v (Sum.elim .u (Sum.elim .cap (Sum.elim .p (Sum.elim .q .l))))
  refine Finite.of_surjective e ?_
  rintro (i | i | i | i | i | i)
  exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inr (.inr (.inl i)), rfl⟩, ⟨.inr (.inr (.inr (.inl i))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inl i)))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inr i)))), rfl⟩]

section

variable {κ Λ : Type} {r n m : ℕ} {f g : ℕ → ℝ} {E : κ → Ell} {ok : ZMod n → ZMod m → Prop} {L : Λ → FF r}

theorem pnt_apply (p q : ℝ × ℝ) (τ : Fin r → ℝ) (w : FF r) : pnt p q τ w = T p q w.1 + ∑ j, τ j * w.2 j := by
  simp only [pnt, LinearMap.coprod_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]; rfl

theorem pnt_base (p q : ℝ × ℝ) (τ : Fin r → ℝ) (e : F5) : pnt p q τ (e, 0) = T p q e := by rw [pnt_apply]; simp

theorem pnt_e (p q : ℝ × ℝ) (τ : Fin r → ℝ) (j : Fin r) : pnt p q τ (0, Pi.single j 1) = τ j := by
  rw [pnt_apply]
  have : T p q (0 : F5) = 0 := by simp [T]
  simp [this, Pi.single_apply]

theorem T_one (p q : ℝ × ℝ) : T p q PT4.Dim.one = 1 := by simp [T, PT4.Dim.one]

theorem pnt_q (p q : ℝ × ℝ) (τ : Fin r → ℝ) (j : Fin r) : pnt p q τ (qq j) = 1 - τ j := by
  have : (qq j : FF r) = (PT4.Dim.one, 0) - (0, Pi.single j 1) := by simp [qq]
  rw [this, map_sub, pnt_base, pnt_e, T_one]

/-- the values on the list of a base -/
noncomputable def vlst (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (L : Λ → FF r) (p q : ℝ × ℝ) (τ : Fin r → ℝ) : Ix n m κ r Λ → ℝ
  | .v i => sv n f i.val p
  | .u i => sv m g i.val q
  | .cap k => T p q (E k).vec
  | .p j => τ j
  | .q j => 1 - τ j
  | .l i => pnt p q τ (L i)

theorem pnt_vec (p q : ℝ × ℝ) (τ : Fin r → ℝ) (i) : pnt p q τ ((gbase n m f g E ok).vec L i) = vlst n m f g E L p q τ i := by
  rcases i with i | i | k | j | j | i
  · exact (pnt_base _ _ _ _).trans (T_A (m := m) (f := f) (g := g) (E := E) p q i)
  · exact (pnt_base _ _ _ _).trans (T_B (n := n) (f := f) (g := g) (E := E) p q i)
  · exact pnt_base _ _ _ _
  · exact pnt_e _ _ _ _
  · exact pnt_q _ _ _ _
  · rfl

/-- NORMAL FORM: a form that is >= 0 on sides, caps, s_i, 1 - s_i is the value at a point, up to a factor -/
theorem nf [NeZero n] [NeZero m] (G : Grid n m f g E) {φ : Dual ℝ (FF r)} (h0 : φ ≠ 0) (h : ∀ i, 0 ≤ φ ((gbase n m f g E ok).vec L i)) :
    ∃ (c : ℝ) (p q : ℝ × ℝ) (τ : Fin r → ℝ), 0 < c ∧ φ = c • pnt p q τ := by
  classical
  set ψ : Dual ℝ F5 := φ ∘ₗ LinearMap.inl ℝ F5 (Fin r → ℝ) with hψ
  have e1 : ∀ e, φ ((e, 0) : FF r) = ψ e := fun e => rfl
  have q0 : ∀ j, φ (qq j) = ψ PT4.Dim.one - φ (pp j) := fun j => by
    have : (qq j : FF r) = (PT4.Dim.one, 0) - pp j := by simp [qq, pp]
    rw [this, map_sub, e1]
  have nn : ∀ v, 0 ≤ ψ (gvec n m f g E v) := by
    rintro (i | i | i)
    · exact h (.v i)
    · exact h (.u i)
    · exact h (.cap i)
  have hz : ψ ≠ 0 := by
    intro hz
    refine h0 (LinearMap.ext fun w => ?_)
    rw [show φ w = _ from PT4.Dim.K.dual_split φ w.1 w.2, e1, hz]
    simp only [LinearMap.zero_apply, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    have a1 : 0 ≤ φ (pp j) := h (.p j)
    have a2 : 0 ≤ φ (qq j) := h (.q j)
    rw [q0, hz, LinearMap.zero_apply] at a2
    rw [show φ (0, Pi.single j 1) = φ (pp j) from rfl, show φ (pp j) = 0 by linarith, mul_zero]
  obtain ⟨c, p, q, c0, e⟩ := norm_form G hz nn
  refine ⟨c, p, q, fun j => φ (pp j) / c, c0, LinearMap.ext fun w => ?_⟩
  rw [show φ w = _ from PT4.Dim.K.dual_split φ w.1 w.2, e1, e, LinearMap.smul_apply, LinearMap.smul_apply, pnt_apply, smul_eq_mul, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  show w.2 j * φ (pp j) = _
  field_simp

/-- the zeros of an extreme form: tau is a corner and (p,q) is extreme for the base -/
theorem rk_base {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hl : ∀ i, pnt p q τ (L i) ≠ 0)
    (hr : ∀ D : Dual ℝ (FF r), (∀ i, pnt p q τ ((gbase n m f g E ok).vec L i) = 0 → D ((gbase n m f g E ok).vec L i) = 0) → ∃ c : ℝ, D = c • pnt p q τ) : Rk n m f g E p q := by
  classical
  have cor : ∀ j, τ j = 0 ∨ τ j = 1 := by
    intro j
    by_contra hc
    push Not at hc
    obtain ⟨c, hc'⟩ := hr ((LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ F5 (Fin r → ℝ)) fun i hi => by
      rw [pnt_vec] at hi
      rcases i with i | i | k | i | i | i
      · rfl
      · rfl
      · rfl
      · have hi : τ i = 0 := hi
        have : i ≠ j := fun e => hc.1 (e ▸ hi)
        show (Pi.single i 1 : Fin r → ℝ) j = 0
        simp [Ne.symm this]
      · have hi : 1 - τ i = 0 := hi
        have : i ≠ j := fun e => hc.2 (by rw [← e]; linarith)
        show (-(Pi.single i 1 : Fin r → ℝ)) j = 0
        simp [Ne.symm this]
      · exact absurd hi (hl i)
    have a := LinearMap.congr_fun hc' ((PT4.Dim.one, 0) : FF r)
    have b := LinearMap.congr_fun hc' ((0, Pi.single j 1) : FF r)
    rw [LinearMap.smul_apply, pnt_base, T_one] at a
    rw [LinearMap.smul_apply, pnt_e] at b
    have a : (0 : ℝ) = c * 1 := a
    have b : (Pi.single j 1 : Fin r → ℝ) j = c * τ j := b
    rw [Pi.single_eq_same, show c = 0 by linarith, zero_mul] at b
    exact one_ne_zero b
  intro D hD
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin r → ℝ, ∀ j, σ j = if τ j = 0 then 0 else D PT4.Dim.one := ⟨_, fun _ => rfl⟩
  let D' : Dual ℝ (FF r) := D.coprod (∑ j, σ j • LinearMap.proj j)
  have d0 : ∀ e, D' ((e, 0) : FF r) = D e := fun e => by simp [D']
  have d1 : ∀ j, D' ((0, Pi.single j 1) : FF r) = if τ j = 0 then 0 else D PT4.Dim.one := fun j => by rw [← hσ]; simp [D', Pi.single_apply]
  obtain ⟨c, hc⟩ := hr D' fun i hi => by
    rcases i with i | i | k | i | i | i
    · exact (d0 _).trans (hD (.inl i) ((pnt_base _ _ _ _).symm.trans hi))
    · exact (d0 _).trans (hD (.inr (.inl i)) ((pnt_base _ _ _ _).symm.trans hi))
    · exact (d0 _).trans (hD (.inr (.inr k)) ((pnt_base _ _ _ _).symm.trans hi))
    · rw [pnt_vec] at hi
      have hi : τ i = 0 := hi
      exact (d1 i).trans (ite_eq_left hi)
    · rw [pnt_vec] at hi
      have hi : 1 - τ i = 0 := hi
      have e : ((gbase n m f g E ok).vec L (.q i) : FF r) = (PT4.Dim.one, 0) - (0, Pi.single i 1) := by simp [Base.vec, qq]
      rw [e, map_sub, d0, d1, ite_eq_right (by intro k; rw [k] at hi; norm_num at hi), sub_self]
    · exact absurd hi (hl i)
  exact ⟨c, LinearMap.ext fun e => by
    have := LinearMap.congr_fun hc ((e, 0) : FF r)
    rw [d0, LinearMap.smul_apply, pnt_base] at this
    exact this⟩

end

section

variable {S α κ Λ : Type} {n m : ℕ} {f : S → ℕ → ℝ} {g : ℕ → ℝ} {E : S → κ → Ell} {ok : ZMod n → ZMod m → Prop} {x : S → α → ℝ} {q0 : ℕ} {h : ℝ} {t0 nb r0 mb : ℕ}

theorem inc_box {n nb t0 : ℕ} {f : ℕ → ℝ} {h : ℝ} (hf : Inc1 n f) (hn : 3 ≤ nb) (tn : t0 + nb ≤ n) (c : f t0 = -h ∧ f (t0 + (nb - 1)) = h) {t : ℕ} (ht : t < nb) : |f (t0 + t)| ≤ h := by
  have a : f t0 ≤ f (t0 + t) := by
    rcases Nat.eq_zero_or_pos t with rfl | k
    · rfl
    · exact (hf _ _ (by omega) (by omega)).le
  have b : f (t0 + t) ≤ f (t0 + (nb - 1)) := by
    rcases (by omega : t ≤ nb - 1).lt_or_eq with k | k
    · exact (hf _ _ (by omega) (by omega)).le
    · rw [k]
  rw [abs_le]; constructor <;> linarith [c.1, c.2]

theorem MovFam.emb (M : MovFam n m f g E ok x q0) (hh : h ≤ 2 * q0 + 3) (B : Box n m f g h t0 nb r0 mb) (s : S) :
    Emb n m nb mb t0 r0 (f s) g (fun t => f s (t0 + t)) (fun c => g (r0 + c)) (E s) (fun e : Empty => (e.elim : Ell)) where
  G := M.grid s
  t1 := by
    rcases Nat.eq_zero_or_pos t0 with k | k
    · have := (B.c s).1; rw [k] at this; linarith [(M.bdc s).1]
    · exact k
  t2 := by
    refine lt_of_le_of_ne B.tn fun k => ?_
    have := (B.c s).2
    rw [show t0 + (nb - 1) = n - 1 by have := B.hn; omega] at this
    linarith [(M.bdc s).2]
  r1 := by
    rcases Nat.eq_zero_or_pos r0 with k | k
    · have := B.r.1; rw [k] at this; linarith [M.bdr.1]
    · exact k
  r2 := by
    refine lt_of_le_of_ne B.rm fun k => ?_
    have := B.r.2
    rw [show r0 + (mb - 1) = m - 1 by have := B.hm; omega] at this
    linarith [M.bdr.2]
  ef := fun _ _ => rfl
  eg := fun _ _ => rfl
  bd := fun e => e.elim
  bA := fun e => e.elim
  bB := fun e => e.elim
  free := fun k t c ht hc => M.caps s k _ _ (by have := B.tn; omega) (by have := B.rm; omega) ((inc_box (M.grid s).hf B.hn B.tn (B.c s) ht).trans hh)
    ((inc_box (M.grid s).hg B.hm B.rm B.r hc).trans hh)

/-- a point of the long polygon under the chord is a point of the polygon of the box, strictly under its closing side -/
theorem under {n nb t0 : ℕ} {f : ℕ → ℝ} {h : ℝ} (hn : 3 ≤ nb) (tn : t0 + nb ≤ n) (c : f t0 = -h ∧ f (t0 + (nb - 1)) = h) {p : ℝ × ℝ} (hp : PG n f p) (k : p.2 < h ^ 2) :
    PG nb (fun t => f (t0 + t)) p ∧ 0 < sv nb (fun t => f (t0 + t)) (nb - 1) p := by
  have cl : 0 < sv nb (fun t => f (t0 + t)) (nb - 1) p := by
    rw [sv_cl (by omega)]
    show 0 < -p.2 + (f (t0 + (nb - 1)) + f (t0 + 0)) * p.1 - f (t0 + (nb - 1)) * f (t0 + 0)
    rw [Nat.add_zero, c.1, c.2]; nlinarith
  refine ⟨fun t ht => ?_, cl⟩
  by_cases l : t + 1 < nb
  · have := hp (t0 + t) (by omega)
    rw [sv_reg (by omega)] at this
    rw [sv_reg l]; exact this
  · rw [show t = nb - 1 by omega]; exact cl.le

/-- the box forms, with the box as a grid without caps -/
theorem boxG (M : MovFam n m f g E ok x q0) (B : Box n m f g h t0 nb r0 mb) (s : S) : Grid nb mb (fun t => f s (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => (e.elim : Ell)) :=
  bare B.hn B.hm (fun a b k k' => (M.grid s).hf _ _ (by omega) (by have := B.tn; omega)) (fun a b k k' => (M.grid s).hg _ _ (by omega) (by have := B.rm; omega))

/-- (A) a point strictly under the two chords of the box -/
theorem inbox (M : MovFam n m f g E ok x q0) (hh : h ≤ 2 * q0 + 3) (B : Box n m f g h t0 nb r0 mb) {r : ℕ} {L : S → Λ → FF r} (WL : OneLat (wlist f g t0 nb r0 mb L)) (s s' : S)
    {p q : ℝ × ℝ} {τ : Fin r → ℝ} (h1 : ∀ i, 0 ≤ vlst n m (f s) g (E s) (L s) p q τ i) (hp : p.2 < h ^ 2) (hq : q.2 < h ^ 2) :
    ∃ φ' : Dual ℝ (FF r), (∀ i, 0 ≤ φ' ((gbase n m (f s') g (E s') ok).vec (L s') i)) ∧ ∀ i, φ' ((gbase n m (f s') g (E s') ok).vec (L s') i) = 0 ↔ vlst n m (f s) g (E s) (L s) p q τ i = 0 := by
  have hn := B.hn; have hm := B.hm
  have e := M.emb hh B s; have e' := M.emb hh B s'
  have : NeZero n := ⟨by have := B.tn; omega⟩
  have : NeZero m := ⟨by have := B.rm; omega⟩
  have : NeZero nb := ⟨by omega⟩
  have : NeZero mb := ⟨by omega⟩
  have hP : PG n (f s) p := fun t ht => by have := h1 (.v (t : ZMod n)); simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  have hQ : PG m g q := fun t ht => by have := h1 (.u (t : ZMod m)); simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  obtain ⟨p1, p2⟩ := under hn B.tn (B.c s) hP hp
  obtain ⟨q1, q2⟩ := under hm B.rm B.r hQ hq
  -- the window list of s
  obtain ⟨φ', y1, y2⟩ := WL s s' (pnt p q τ) (by
    intro i
    show 0 ≤ pnt p q τ ((gbase _ _ _ _ _ _).vec (L s) i)
    rw [pnt_vec]
    rcases i with i | i | k | j | j | i
    · exact p1 _ (ZMod.val_lt i)
    · exact q1 _ (ZMod.val_lt i)
    · exact k.elim
    · exact h1 (.p j)
    · exact h1 (.q j)
    · exact h1 (.l i))
  have y2 : ∀ i, φ' (wlist f g t0 nb r0 mb L s' i) = 0 ↔ vlst nb mb (fun t => f s (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => (e.elim : Ell)) (L s) p q τ i = 0 := fun i => by
    rw [y2 i, ← pnt_vec (ok := fun _ _ => True)]; rfl
  have lA : ((nb - 1 : ℕ) : ZMod nb).val = nb - 1 := ZMod.val_natCast_of_lt (by omega)
  have lB : ((mb - 1 : ℕ) : ZMod mb).val = mb - 1 := ZMod.val_natCast_of_lt (by omega)
  have φ0 : φ' ≠ 0 := by
    rintro rfl
    have := (y2 (.v ((nb - 1 : ℕ) : ZMod nb))).1 rfl
    simp only [vlst, lA] at this
    exact p2.ne' this
  obtain ⟨c, p', q', τ', c0, eφ⟩ := nf (boxG M B s') (ok := fun _ _ => True) φ0 y1
  have v' : ∀ i, φ' (wlist f g t0 nb r0 mb L s' i) = c * vlst nb mb (fun t => f s' (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => (e.elim : Ell)) (L s') p' q' τ' i := fun i => by
    rw [← pnt_vec (ok := fun _ _ => True), eφ]; rfl
  have z1 : ∀ i, 0 ≤ vlst nb mb (fun t => f s' (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => (e.elim : Ell)) (L s') p' q' τ' i := fun i => nonneg_of_mul_nonneg_right (by rw [← v']; exact y1 i) c0
  have z2 : ∀ i, vlst nb mb (fun t => f s' (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => (e.elim : Ell)) (L s') p' q' τ' i = 0 ↔
      vlst nb mb (fun t => f s (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => (e.elim : Ell)) (L s) p q τ i = 0 := fun i => by
    rw [← y2, v', mul_eq_zero, or_iff_right c0.ne']
  have p1' : PG nb (fun t => f s' (t0 + t)) p' := fun t ht => by have := z1 (.v (t : ZMod nb)); simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  have q1' : PG mb (fun c => g (r0 + c)) q' := fun t ht => by have := z1 (.u (t : ZMod mb)); simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  have p2' : 0 < sv nb (fun t => f s' (t0 + t)) (nb - 1) p' := lt_of_le_of_ne (p1' _ (by omega)) fun k => by
    have := z2 (.v ((nb - 1 : ℕ) : ZMod nb))
    simp only [vlst, lA] at this
    exact p2.ne' (this.1 k.symm)
  have q2' : 0 < sv mb (fun c => g (r0 + c)) (mb - 1) q' := lt_of_le_of_ne (q1' _ (by omega)) fun k => by
    have := z2 (.u ((mb - 1 : ℕ) : ZMod mb))
    simp only [vlst, lB] at this
    exact q2.ne' (this.1 k.symm)
  obtain ⟨S1, S2⟩ := e.sides (boxG M B s).hf hn (boxG M B s).hg hm p1 q1 p2 q2
  obtain ⟨S1', S2'⟩ := e'.sides (boxG M B s').hf hn (boxG M B s').hg hm p1' q1' p2' q2'
  have key : ∀ i, 0 ≤ vlst n m (f s') g (E s') (L s') p' q' τ' i ∧ (vlst n m (f s') g (E s') (L s') p' q' τ' i = 0 ↔ vlst n m (f s) g (E s) (L s) p q τ i = 0) := by
    rintro (i | i | k | j | j | i)
    · have a := S1 _ (ZMod.val_lt i); have a' := S1' _ (ZMod.val_lt i)
      simp only [vlst]
      split_ifs at a a' with l
      · rw [a, a']
        have k1 := z1 (.v ((i.val - t0 : ℕ) : ZMod nb)); have k2 := z2 (.v ((i.val - t0 : ℕ) : ZMod nb))
        simp only [vlst, ZMod.val_natCast_of_lt (show i.val - t0 < nb by omega)] at k1 k2
        exact ⟨k1, k2⟩
      · exact ⟨a'.le, fun q => absurd q a'.ne', fun q => absurd q a.ne'⟩
    · have a := S2 _ (ZMod.val_lt i); have a' := S2' _ (ZMod.val_lt i)
      simp only [vlst]
      split_ifs at a a' with l
      · rw [a, a']
        have k1 := z1 (.u ((i.val - r0 : ℕ) : ZMod mb)); have k2 := z2 (.u ((i.val - r0 : ℕ) : ZMod mb))
        simp only [vlst, ZMod.val_natCast_of_lt (show i.val - r0 < mb by omega)] at k1 k2
        exact ⟨k1, k2⟩
      · exact ⟨a'.le, fun q => absurd q a'.ne', fun q => absurd q a.ne'⟩
    · have a : 0 < T p q (E s k).vec := e.pos (boxG M B s).hf hn (boxG M B s).hg hm k p1 q1
      have a' : 0 < T p' q' (E s' k).vec := e'.pos (boxG M B s').hf hn (boxG M B s').hg hm k p1' q1'
      exact ⟨a'.le, fun q => absurd q a'.ne', fun q => absurd q a.ne'⟩
    · exact ⟨z1 (.p j), z2 (.p j)⟩
    · exact ⟨z1 (.q j), z2 (.q j)⟩
    · exact ⟨z1 (.l i), z2 (.l i)⟩
  exact ⟨pnt p' q' τ', fun i => by rw [pnt_vec]; exact (key i).1, fun i => by rw [pnt_vec]; exact (key i).2⟩

end

/-- PART 8: ONE LATTICE OF THE WHOLE LIST -/
theorem whole : Whole := by
  intro S α κ Λ _ _ n m f g E ok x q0 M h h0 hh t0 nb r0 mb B r L PL WL s s' φ hφ
  have hn := B.hn; have hm := B.hm; have tn := B.tn; have rm := B.rm
  have e := M.emb hh B s; have e' := M.emb hh B s'
  have G := M.grid s; have G' := M.grid s'
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have := finite_Ix n m κ r Λ
  refine cone_ind ((gbase n m (f s) g (E s) ok).vec (L s)) (fun D hD => PT4.Dim.K.base_span (M.good s) D fun i _ => hD i)
    (fun Z => ∃ φ' : Dual ℝ (FF r), (∀ i, 0 ≤ φ' ((gbase n m (f s') g (E s') ok).vec (L s') i)) ∧ ∀ i, φ' ((gbase n m (f s') g (E s') ok).vec (L s') i) = 0 ↔ i ∈ Z) ?_ ?_ ?_ φ hφ
  · exact ⟨0, fun v => le_rfl, fun v => by simp⟩
  · rintro Z Z' ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    refine ⟨a + b, fun v => add_nonneg (a1 v) (b1 v), fun v => ?_⟩
    rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v) (b1 v), a2, b2]; rfl
  clear hφ φ
  intro φ φ0 hφ hr
  obtain ⟨c, p, q, τ, c0, rfl⟩ := nf G φ0 hφ
  have va : ∀ i, (c • pnt p q τ) ((gbase n m (f s) g (E s) ok).vec (L s) i) = c * vlst n m (f s) g (E s) (L s) p q τ i := fun i => by rw [← pnt_vec (ok := ok)]; rfl
  have h1 : ∀ i, 0 ≤ vlst n m (f s) g (E s) (L s) p q τ i := fun i => nonneg_of_mul_nonneg_right (by rw [← va]; exact hφ i) c0
  have z : ∀ i, (c • pnt p q τ) ((gbase n m (f s) g (E s) ok).vec (L s) i) = 0 ↔ vlst n m (f s) g (E s) (L s) p q τ i = 0 := fun i => by rw [va, mul_eq_zero, or_iff_right c0.ne']
  suffices Q : ∃ φ' : Dual ℝ (FF r), (∀ i, 0 ≤ φ' ((gbase n m (f s') g (E s') ok).vec (L s') i)) ∧ ∀ i, φ' ((gbase n m (f s') g (E s') ok).vec (L s') i) = 0 ↔ vlst n m (f s) g (E s) (L s) p q τ i = 0 by
    obtain ⟨φ', a, b⟩ := Q
    exact ⟨φ', a, fun i => (b i).trans (z i).symm⟩
  have hP : PG n (f s) p := fun t ht => by have := h1 (.v (t : ZMod n)); simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  have hQ : PG m g q := fun t ht => by have := h1 (.u (t : ZMod m)); simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  have hτ : ∀ j, 0 ≤ τ j ∧ τ j ≤ 1 := fun j => ⟨h1 (.p j), by have : 0 ≤ 1 - τ j := h1 (.q j); linarith⟩
  by_cases c1 : ∃ i, pnt p q τ (L s i) = 0
  · -- (B) an element of L s is 0
    obtain ⟨i, hi⟩ := c1
    obtain ⟨a, b⟩ := PL s p q τ hP hQ (fun k => h1 (.cap k)) hτ i hi.le
    exact inbox M hh B WL s s' h1 a b
  -- (C) L s is > 0
  push Not at c1
  obtain ⟨ψ, x1, x2⟩ := PT4.Cls.lattice G G' (M.same s s') (PT4.Arith.TL p q) (by
    rintro (i | i | k)
    · show 0 ≤ T p q _
      rw [T_A]; exact h1 (.v i)
    · show 0 ≤ T p q _
      rw [T_B]; exact h1 (.u i)
    · exact h1 (.cap k))
  have ψ0 : ψ ≠ 0 := by
    rintro rfl
    have := PT4.Fb.span0 G (PT4.Arith.TL p q) fun v => (x2 v).1 rfl
    have := LinearMap.congr_fun this PT4.Dim.one
    have : T p q PT4.Dim.one = 0 := this
    rw [T_one] at this; exact one_ne_zero this
  obtain ⟨c', p', q', c0', eψ⟩ := norm_form G' ψ0 x1
  have vψ : ∀ e, ψ e = c' * T p' q' e := fun e => by rw [eψ]; rfl
  have y1 : ∀ v, 0 ≤ T p' q' (gvec n m (f s') g (E s') v) := fun v => nonneg_of_mul_nonneg_right (by rw [← vψ]; exact x1 v) c0'
  have y2 : ∀ v, T p' q' (gvec n m (f s') g (E s') v) = 0 ↔ T p q (gvec n m (f s) g (E s) v) = 0 := fun v => by
    have := x2 v
    rw [vψ, mul_eq_zero, or_iff_right c0'.ne'] at this
    exact this
  have hP' : PG n (f s') p' := fun t ht => by have := y1 (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
  have hQ' : PG m g q' := fun t ht => by have := y1 (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
  by_cases c2 : ∀ i, 0 < pnt p' q' τ (L s' i)
  · -- the same tau
    refine ⟨pnt p' q' τ, fun i => ?_, fun i => ?_⟩
    · rw [pnt_vec]
      rcases i with i | i | k | j | j | i
      · exact hP' _ (ZMod.val_lt i)
      · exact hQ' _ (ZMod.val_lt i)
      · exact y1 (.inr (.inr k))
      · exact h1 (.p j)
      · exact h1 (.q j)
      · exact (c2 i).le
    · rw [pnt_vec]
      rcases i with i | i | k | j | j | i
      · have := y2 (.inl i); rwa [T_A, T_A] at this
      · have := y2 (.inr (.inl i)); rwa [T_B, T_B] at this
      · exact y2 (.inr (.inr k))
      · exact Iff.rfl
      · exact Iff.rfl
      · exact iff_of_false (c2 i).ne' (c1 i)
  -- (p',q') is strictly under the chords
  push Not at c2
  obtain ⟨i, hi⟩ := c2
  obtain ⟨a, b⟩ := PL s' p' q' τ hP' hQ' (fun k => y1 (.inr (.inr k))) hτ i hi
  obtain ⟨p1', p2'⟩ := under hn B.tn (B.c s') hP' a
  obtain ⟨q1', q2'⟩ := under hm B.rm B.r hQ' b
  obtain ⟨S1', S2'⟩ := e'.sides (boxG M B s').hf hn (boxG M B s').hg hm p1' q1' p2' q2'
  have cp : ∀ k, T p q (E s k).vec ≠ 0 := fun k k0 => (e'.pos (boxG M B s').hf hn (boxG M B s').hg hm k p1' q1').ne' ((y2 (.inr (.inr k))).2 k0)
  have rk : Rk n m (f s) g (E s) p q := rk_base (ok := ok) c1 fun D hD => by
    obtain ⟨d, hd⟩ := hr D fun i hi => hD i (by rw [z] at hi; rw [pnt_vec]; exact hi)
    exact ⟨d * c, by rw [hd, smul_smul]⟩
  rcases PT4.Cls.extreme G hP hQ rk with ⟨t, u, ht, hu, ep, eq⟩ | ⟨t, u, t', u', θ, k, -, -, -, -, -, -, -, -, -, -, -, ex, e0, -⟩
  swap
  · have := cp k
    rw [ex, PT4.Arith.T_vec, PT4.Arith.T_vec, e0] at this
    exact absurd rfl this
  -- a cell: its sides are sides of the box
  have inA : ∀ i < n, sv n (f s) i p = 0 → t0 ≤ i ∧ i + 1 < t0 + nb := fun i hi h0 => by
    by_contra l
    have := S1' i hi
    rw [ite_eq_right l] at this
    have k := y2 (.inl (i : ZMod n))
    rw [T_A, T_A, ZMod.val_natCast_of_lt hi] at k
    exact this.ne' (k.2 h0)
  have inB : ∀ i < m, sv m g i q = 0 → r0 ≤ i ∧ i + 1 < r0 + mb := fun i hi h0 => by
    by_contra l
    have := S2' i hi
    rw [ite_eq_right l] at this
    have k := y2 (.inr (.inl (i : ZMod m)))
    rw [T_B, T_B, ZMod.val_natCast_of_lt hi] at k
    exact this.ne' (k.2 h0)
  have t1 := e.t1; have r1 := e.r1
  have a1 := inA t ht (by rw [ep]; exact (PT4.Cls.sv_pt G.hf G.hn ht ht).2.2 (.inl rfl))
  have a2 := inA (t - 1) (by omega) (by rw [ep]; exact (PT4.Cls.sv_pt G.hf G.hn (by omega) ht).2.2 (.inr (.inl (by omega))))
  have b1 := inB u hu (by rw [eq]; exact (PT4.Cls.sv_pt G.hg G.hm hu hu).2.2 (.inl rfl))
  have b2 := inB (u - 1) (by omega) (by rw [eq]; exact (PT4.Cls.sv_pt G.hg G.hm (by omega) hu).2.2 (.inr (.inl (by omega))))
  refine inbox M hh B WL s s' h1 ?_ ?_
  · rw [ep]
    have u1 := G.hf t0 t (by omega) ht
    have u2 := G.hf t (t0 + (nb - 1)) (by omega) (by omega)
    rw [(B.c s).1] at u1; rw [(B.c s).2] at u2
    show f s t ^ 2 < h ^ 2
    nlinarith
  · rw [eq]
    have u1 := G.hg r0 u (by omega) hu
    have u2 := G.hg u (r0 + (mb - 1)) (by omega) (by omega)
    rw [B.r.1] at u1; rw [B.r.2] at u2
    show g u ^ 2 < h ^ 2
    nlinarith

end PT4.Dm

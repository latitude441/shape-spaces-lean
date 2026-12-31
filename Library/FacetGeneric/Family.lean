/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Shift
public import Library.FacetLists.Reg
public import Library.FacetLists.Block
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.BasicSys.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The finite theorem on facets that vary with the class (finite form of Theorem B).
`family`: let S = Basic E H be a non-empty basic set over Q, let x y be n increasing regular functions on S with values between the rational numbers a and b, and let the window with the columns a, x y, b (they MOVE WITH THE CLASS) and mb rows carry caps D y, W y and pins such that (Win) all tables are the same for all y and CONDITION (6) holds: the windows have the same faces by names. Let F y be 3-polytopes marked in the window (Mark). Then for each N there is one combinatorial type of 4-polytopes with more than N vertices and one list e of vertices such that the classes with names are exactly S, and in EVERY realization of the class y the list e is a facet that is projectively F y, vertex by vertex. `list_family`: the same for a finite list F_1, .., F_k (they may be equal) with algebraic window columns: exactly k classes.
(1) Scale the columns to (0,1); the graph of the scaled columns is a basic set in bijection with S. (3) Above all rows of the core add mb+1 free rows; the window, moved there by an affine map (`Win.tr`), gives a host (`core_host`). (4) `Host.facets`.

Notes on the statements. `Win.lat` is condition (6) = equal data; it is a hypothesis on the window alone. PU6.IsPolytope, PU6.IsCombIso, PU6.IsProjIso, PT4.Lock.FacetProj are the definitions; the realization w has any names (sigma) and no nearness condition; e does not depend on y. "Exactly the classes S": the Q y are pairwise not equivalent with names and each realization is equivalent to exactly one of them. No cited theorem, no table.

=== STATEMENTS
* col_box, core_host, comap : Let S be the non-empty solution set in R^s of finitely many polynomial equations = 0 and strict inequalities > 0 with rational coefficients, and let a window have n increasing columns that are regular functions of y in S with values between two rational border columns, consecutive integer rows, and marked 3-polytopes F_y, y in S, such that the windows for all y have the same zero sets of non-negative forms. Then the family F_y, y in S, is served, for every N (`family`; `Serves` is the word SERVED of the row, for any index set). The same holds for a finite list of windows whose columns are algebraic numbers.
-/

/-! # Facet generic: family

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (gvec Inc1 PG sv)

open PT4.Fp (WCore Reg graph)

namespace PT4.Fb

open PT4.Fv (E5)

/-- the columns a, v 0, .., v (n-1), b -/
noncomputable def bx (a b : ℝ) {n : ℕ} (v : Fin n → ℝ) (t : ℕ) : ℝ := if t = 0 then a else if h : t - 1 < n then v ⟨t - 1, h⟩ else b

theorem bx_aff (a b α c : ℝ) {n : ℕ} (v : Fin n → ℝ) : (fun t => α * bx a b v t + c) = bx (α * a + c) (α * b + c) fun j => α * v j + c := by
  funext t; unfold bx; split_ifs <;> rfl

section

variable {Λ Y ι β O J : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell}

theorem col_box (nm : Names N1 pl ξ) {n c : ℕ} (hc : c + 2 ≤ N1) (p : Fin n → Λ) (hp : ∀ j, pl (p j) = c) (hs : ∀ a, pl a = c → ∃ j, p j = a) (hm : ∀ y, StrictMono fun j => ξ y (p j)) (y0 : Y) :
    ∃ t0, (0 < c → 0 < t0) ∧ t0 + (n + 2) < N1 + Fintype.card Λ + 100 + 1 ∧ ∀ y t, t < n + 2 → col N1 (XF (ξ y)) (t0 + t) = bx c (c + 1) (fun j => ξ y (p j)) t := by
  -- the names
  let ν : ℕ → ℕ ⊕ Λ := fun t => if t = 0 then .inl c else if h : t - 1 < n then .inr (p ⟨t - 1, h⟩) else .inl (c + 1)
  have νv : ∀ y t, cv (ξ y) (ν t) = bx c (c + 1) (fun j => ξ y (p j)) t := by
    intro y t; simp only [ν, bx]
    split_ifs
    · rfl
    · rfl
    · show ((c + 1 : ℕ) : ℝ) = _; push_cast; rfl
  have νi : ∀ t, In N1 (ν t) := by
    intro t; simp only [ν]
    split_ifs
    · show c ≤ N1 + 100; omega
    · trivial
    · show c + 1 ≤ N1 + 100; omega
  have hg := nm.good y0
  have nn' := nm.nn_eq y0
  have bd : ∀ j, (c : ℝ) < ξ y0 (p j) ∧ ξ y0 (p j) < c + 1 := fun j => by have := nm.bd y0 (p j); rwa [hp] at this
  have inc : ∀ t, t + 1 < n + 2 → bx c (c + 1) (fun j => ξ y0 (p j)) t < bx c (c + 1) (fun j => ξ y0 (p j)) (t + 1) := by
    intro t ht
    unfold bx
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · simp only [ite_true, Nat.zero_add, one_ne_zero, ite_false]
      split_ifs
      · exact (bd _).1
      · linarith
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega : t - 1 < n)]
      split_ifs with h
      · exact hm y0 (show (⟨t - 1, _⟩ : Fin n) < ⟨t + 1 - 1, h⟩ from by show t - 1 < t + 1 - 1; omega)
      · exact (bd _).2
  obtain ⟨t0, h1, h2⟩ := nm.col_of y0 (νi 0)
  have lt_of : ∀ {i j : ℕ}, i < N1 + Fintype.card Λ + 100 + 1 → col N1 (XF (ξ y0)) i < col N1 (XF (ξ y0)) j → i < j := fun {i j} hi k => by
    by_contra q
    rcases (not_lt.1 q).lt_or_eq with q | q
    · exact absurd (col_mono hg q (by rw [nn']; exact hi)) (not_lt.2 k.le)
    · rw [q] at k; exact lt_irrefl _ k
  have step : ∀ t, t < n + 2 → t0 + t < N1 + Fintype.card Λ + 100 + 1 ∧ col N1 (XF (ξ y0)) (t0 + t) = cv (ξ y0) (ν t) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨h1, h2⟩
    | succ t ih =>
      intro ht
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨u, u1, u2⟩ := nm.col_of y0 (νi (t + 1))
      have lt := inc t ht
      rw [← νv, ← νv, ← a2, ← u2] at lt
      have l := lt_of a1 lt
      rcases (by omega : t0 + (t + 1) ≤ u).lt_or_eq with q | q
      · exfalso
        -- a column between two neighbours
        obtain ⟨τ, -, e⟩ := nm.col_name y0 (t := t0 + (t + 1)) (by omega)
        have k1 := col_mono hg (show t0 + t < t0 + (t + 1) by omega) (by rw [nn']; omega)
        have k2 := col_mono hg q (by rw [nn']; exact u1)
        rw [a2, e, νv] at k1
        rw [u2, e, νv] at k2
        have lo : ∀ s, s < n + 2 → (c : ℝ) ≤ bx c (c + 1) (fun j => ξ y0 (p j)) s ∧ bx c (c + 1) (fun j => ξ y0 (p j)) s ≤ c + 1 := by
          intro s _; unfold bx; split_ifs
          · constructor <;> linarith
          · exact ⟨(bd _).1.le, (bd _).2.le⟩
          · constructor <;> linarith
        have c1 := (lo t (by omega)).1.trans_lt k1
        have c2 := k2.trans_le (lo (t + 1) ht).2
        rcases τ with m | a
        · have c1 : (c : ℝ) < (m : ℝ) := c1
          have c2 : (m : ℝ) < c + 1 := c2
          have := Nat.cast_lt.1 c1
          have : m < c + 1 := by exact_mod_cast c2
          omega
        · have c1 : (c : ℝ) < ξ y0 a := c1
          have c2 : ξ y0 a < c + 1 := c2
          obtain ⟨b1, b2⟩ := nm.bd y0 a
          have q1 : pl a < c + 1 := by exact_mod_cast b1.trans c2
          have q2 : c < pl a + 1 := by exact_mod_cast c1.trans b2
          obtain ⟨j, rfl⟩ := hs a (by omega)
          have k1 : bx c (c + 1) (fun j => ξ y0 (p j)) t < ξ y0 (p j) := k1
          have k2 : ξ y0 (p j) < bx c (c + 1) (fun j => ξ y0 (p j)) (t + 1) := k2
          have l1 : t ≤ j := by
            by_contra r
            have : bx c (c + 1) (fun j => ξ y0 (p j)) t = ξ y0 (p ⟨t - 1, by omega⟩) := by
              unfold bx; rw [ite_eq_right (by omega), dite_eq_left (by omega : t - 1 < n)]
            rw [this] at k1
            have := (hm y0).lt_iff_lt.1 k1
            have : t - 1 < j := this
            omega
          have l2 : (j : ℕ) < t := by
            by_contra r
            have : bx c (c + 1) (fun j => ξ y0 (p j)) (t + 1) = ξ y0 (p ⟨t + 1 - 1, by have := j.2; omega⟩) := by
              unfold bx; rw [ite_eq_right (by omega), dite_eq_left (by have := j.2; omega : t + 1 - 1 < n)]
            rw [this] at k2
            have := (hm y0).lt_iff_lt.1 k2
            have : (j : ℕ) < t + 1 - 1 := this
            omega
          omega
      · rw [q]; exact ⟨u1, u2⟩
  refine ⟨t0, fun c0 => ?_, ?_, fun y t ht => ?_⟩
  · rcases Nat.eq_zero_or_pos t0 with q | q
    · rw [q, nm.first y0] at h2
      have : (0 : ℝ) = c := h2
      have : c = 0 := by exact_mod_cast this.symm
      omega
    · exact q
  · obtain ⟨a1, a2⟩ := step (n + 1) (by omega)
    obtain ⟨u, u1, u2⟩ := nm.col_of y0 (τ := .inl (c + 2)) (by show c + 2 ≤ N1 + 100; omega)
    have : bx c (c + 1) (fun j => ξ y0 (p j)) (n + 1) = c + 1 := by
      unfold bx; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have := lt_of (j := u) a1 (by
      rw [a2, u2, νv, this]
      show (c : ℝ) + 1 < ((c + 2 : ℕ) : ℝ)
      push_cast; linarith)
    omega
  · obtain ⟨a1, a2⟩ := step t ht
    obtain ⟨τ, -, e1, e2⟩ := nm.col_tau y0 y a1
    rw [e2, ← νv, nm.cv_inj y0 (e1.symm.trans a2)]

theorem core_host (K : Core N1 M1 pl ξ C) {n mb c : ℕ} (c0 : 0 < c) (hc : c + 2 ≤ N1) (p : Fin n → Λ) (hp : ∀ j, pl (p j) = c) (hs : ∀ a, pl a = c → ∃ j, p j = a) (hm : ∀ y, StrictMono fun j => ξ y (p j)) (y0 : Y)
    {D : Y → β → Ell} {W : Y → O → Ell} {P Q : Y → J → ℝ × ℝ} {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}
    (hW : Win (n + 2) mb (fun y => bx c (c + 1) fun j => ξ y (p j)) (fun r => ((M1 + 1 + r : ℕ) : ℝ)) D W P Q zD zO zA) :
    ∃ t0, Host N1 (M1 + 1 + mb) pl ξ (fun y => Sum.elim (C y) fun e : Empty => e.elim) (n + 2) mb t0 (M1 + 1) (fun y => bx c (c + 1) fun j => ξ y (p j)) D W P Q zD zO zA := by
  obtain ⟨t0, h1, h2, h3⟩ := col_box K.nm hc p hp hs hm y0
  have B : PT4.Fp.Blk N1 M1 (M1 + 1 + mb) ξ (fun (_ : Y) (e : Empty) => (e.elim : Ell)) := by
    constructor
    · omega
    all_goals first | (intro _ e; exact e.elim) | (intro _ _ e; exact e.elim)
  refine ⟨t0, PT4.Fp.Core.block K B, hW, h1 c0, h2, by omega, by omega, h3, fun y => ?_, fun y i t r ht hr => ?_⟩
  · unfold bx
    rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have : ((c + 2 : ℕ) : ℝ) ≤ N1 := by exact_mod_cast hc
    push_cast at this; linarith
  · rcases i with i | e
    · exact (K.sys y).I1 i _ _ (Or.inr (by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))
    · exact e.elim

end

/-- a window over another set of classes -/
theorem Win.comap {S S' β O J : Type} {nb mb : ℕ} {fb : S' → ℕ → ℝ} {gb : ℕ → ℝ} {D : S' → β → Ell} {W : S' → O → Ell} {P Q : S' → J → ℝ × ℝ} {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}
    (H : Win nb mb fb gb D W P Q zD zO zA) (g : S → S') : Win nb mb (fun y => fb (g y)) gb (fun y => D (g y)) (fun y => W (g y)) (fun y => P (g y)) (fun y => Q (g y)) zD zO zA :=
  { hn := H.hn, hm := H.hm, hf := fun _ => H.hf _, hg := H.hg, posD := fun _ => H.posD _, posW := fun _ => H.posW _, bA := fun _ => H.bA _, bB := fun _ => H.bB _, hole := fun _ => H.hole _, far := fun _ => H.far _,
    same := fun _ _ => H.same _ _, wnn := fun _ => H.wnn _, wz := fun _ _ => H.wz _ _, prop := fun _ => H.prop _, lockD := fun _ => H.lockD _, pA := fun _ => H.pA _, pB := fun _ => H.pB _, pz := fun _ => H.pz _,
    dj := fun _ => H.dj _, wj := fun _ => H.wj _, ky := fun _ => H.ky _, kw := fun _ => H.kw _, inj := fun _ => H.inj _, new := fun _ => H.new _, lat := fun _ _ => H.lat _ _ }

end PT4.Fb

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Face.Layout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The existence half for each system in the weak sense (SysW): the points `pol` are the vertices of a 4-polytope, and each valid cell is a face with exactly the vertices of `Inc`.
Disjoint holes were used only for "two caps with proportional vectors are equal" (`vec_ne`). Now: for two caps of the system this is the condition `prop`; if one of the two is a cap of C0, it has a hole cell, there the other one is negative too (the factor is positive), and this is impossible by `disj` if they are different.

Notes on the statements. `PU6.IsPolytope`, `PU6.IsFace` are the definitions. Every system SysW with finitely many caps. Nothing is said on coordinates in a subfield. No cited theorem, no table.

=== STATEMENTS
* vec_ne : For each weak arithmetic system with finitely many caps the points pol (one for each side of the two polygons and one for each cap) are the vertices of a 4-polytope, and each valid cell (t,r) is a face whose vertices are the two sides of the first polygon at the column t, the two sides of the second polygon at the row r and the caps with (t,r) in the rim.
* hole : Each cap of C0 has a hole cell
-/

/-! # Face: exist

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

namespace PT4.Face

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem cap_pos (hA : SysW N1 M1 X C) (c : Kap ι N1 M1 X) : 0 < (cap N1 M1 X C c).la ∧ 0 < (cap N1 M1 X C c).mu := by
  rcases c with i | ⟨d, hd⟩
  · exact hA.ell i
  · show 0 < (cap0 N1 M1 X d).la ∧ 0 < (cap0 N1 M1 X d).mu
    cases d with
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have m1 := col_mono hA.hX (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hA.hX (by omega : t < t + 1) (by simp only [nn]; omega)
      simp only [cap0, eC]
      exact ⟨one_div_pos.2 (mul_pos (by linarith) (by linarith)), by norm_num⟩
    | _ => simp only [cap0, eD, eD', eX, eX']; constructor <;> norm_num

/-- each cap of C0 has a hole cell -/
theorem hole (hA : SysW N1 M1 X C) (d : {c : Ix0 // c.Ok N1 M1 X.card}) : ∃ t r : ℕ, t < nn N1 X ∧ (cap0 N1 M1 X d.1).F (col N1 X t) r < 0 := by
  have hg : Arith.Good N1 X := hA.hX
  have I : ∀ (w : Ell) (a r : ℕ), a ≤ N1 + 100 → w.F a r < 0 → ∃ t r : ℕ, t < nn N1 X ∧ w.F (col N1 X t) r < 0 := by
    intro w a r ha hw
    obtain ⟨t, h1, h2⟩ := col_surj hg (Or.inr ⟨a, ha, rfl⟩)
    exact ⟨t, r, h1, by rw [h2]; exact hw⟩
  obtain ⟨d, hd⟩ := d
  · show ∃ t r : ℕ, t < nn N1 X ∧ (cap0 N1 M1 X d).F (col N1 X t) r < 0
    cases d with
    | rdom z s =>
      have hs := s.isLt
      have hP := PR_spec N1 M1 z
      refine I _ (PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2)) z (by omega) ?_
      simp only [cap0, eD, Ell.F]; ring_nf; norm_num
    | rD j =>
      have hP := PR_spec N1 M1 j
      refine I _ (PR N1 M1 j + 15 + 3 * (j % 3)) j (by omega) ?_
      simp only [cap0, eD', Ell.F]; ring_nf; norm_num
    | rX j =>
      have hP := PR_spec N1 M1 j
      refine I _ (PR N1 M1 j + 24 + 3 * (j % 4)) j (by omega) ?_
      simp only [cap0, eX', Ell.F]; ring_nf; norm_num
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
      refine ⟨t, PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by simp only [nn]; omega, ?_⟩
      simp only [cap0]
      rw [eC_F m1 m2]
      have hp : 0 < (col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t) := mul_pos (by linarith) (by linarith)
      have : (col N1 X t - col N1 X (t - 1)) * (col N1 X t - col N1 X (t + 1)) / ((col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t)) = -1 := by
        rw [div_eq_iff hp.ne']; ring
      rw [this, sub_self]; norm_num
    | cD i =>
      simp only [Ix0.Ok] at hd
      refine I _ i (PC N1 M1 i + 15 + 3 * (i % 3)) (by omega) ?_
      simp only [cap0, eD, Ell.F]; ring_nf; norm_num
    | cX i =>
      simp only [Ix0.Ok] at hd
      refine I _ i (PC N1 M1 i + 24 + 3 * (i % 4)) (by omega) ?_
      simp only [cap0, eX, Ell.F]; ring_nf; norm_num
    | L1 => refine I _ (N1 + 40) (M1 + 45) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num
    | L2 => refine I _ (N1 + 48) (M1 + 45) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num
    | L3 => refine I _ (N1 + 47) (M1 + 56) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num

theorem vec_ne (hA : SysW N1 M1 X C) {c c' : Kap ι N1 M1 X} {k : ℝ} (h : (cap N1 M1 X C c').vec = k • (cap N1 M1 X C c).vec) : c = c' := by
  have p := (cap_pos hA c).2
  have p' := (cap_pos hA c').2
  have h4 : (cap N1 M1 X C c').mu = k * (cap N1 M1 X C c).mu := congrFun h 4
  have hk : 0 < k := by rw [h4] at p'; exact (mul_pos_iff_of_pos_right p).1 p'
  have hF : ∀ x z : ℝ, (cap N1 M1 X C c').F x z = k * (cap N1 M1 X C c).F x z := by
    intro x z
    have := (TL (pt x) (pt z)).map_smul k (cap N1 M1 X C c).vec
    rw [TL_apply, TL_apply, T_vec, smul_eq_mul, ← h, T_vec] at this
    exact this
  rcases c with i | d
  · rcases c' with j | d'
    · rw [hA.prop i j k h]
    · obtain ⟨t, r, ht, hn⟩ := hole hA d'
      have hn' : k * (cap N1 M1 X C (.inl i)).F (col N1 X t) r < 0 := by rw [← hF]; exact hn
      have hc : (cap N1 M1 X C (.inl i)).F (col N1 X t) r < 0 := by
        by_contra q
        exact absurd hn' (not_lt.2 (mul_nonneg hk.le (not_lt.1 q)))
      rcases disj hA _ (.inr d') ht r hc hn.le with e | ⟨_, _, -, e⟩
      · exact e
      · exact absurd e (by simp)
  · obtain ⟨t, r, ht, hn⟩ := hole hA d
    have hn' : (cap N1 M1 X C (.inr d)).F (col N1 X t) r < 0 := hn
    rcases disj hA (.inr d) c' ht r hn' (by rw [hF]; exact (mul_neg_of_pos_of_neg hk hn').le) with e | ⟨_, _, e, -⟩
    · exact e
    · exact absurd e (by simp)

end

end PT4.Face

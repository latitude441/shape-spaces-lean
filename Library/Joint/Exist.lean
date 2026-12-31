/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Joint.Layout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The existence half for the weak system `SysJ` (no rigidity, holes may overlap): the points `pol` are the vertices of a 4-polytope and each valid cell is a face with exactly the vertices of `Inc`.

Notes on the statements. `PU6.IsPolytope`, `PU6.IsFace` are the definitions. No cited theorem, no table.

=== STATEMENTS
* form_val : All forms of valid cells at all vectors
* hole : Each cap of C0 has a hole cell
* out : Some valid cell is not a cell of the vertex v
-/

/-! # Joint: exist

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

namespace PT4.Face.J

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- all forms of valid cells at all vectors -/
theorem form_val (hA : SysJ N1 M1 X C) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (h : ok N1 M1 X C t r) (v : Vtx ι N1 M1 X) :
    0 ≤ TT N1 M1 X t r (vec N1 M1 X C v) ∧ (TT N1 M1 X t r (vec N1 M1 X C v) = 0 ↔ Inc N1 M1 X C t r v) := by
  rcases v with i | j | c
  · have := side_val (n := nn N1 X) (by simp only [nn]; omega) (f := col N1 X) (fun a b h h' => col_mono hA.hX h h') i t
    have e : TT N1 M1 X t r (vec N1 M1 X C (.inl i)) = side (nn N1 X) (col N1 X) i.val 0 + col N1 X t.val * side (nn N1 X) (col N1 X) i.val 1 +
        col N1 X t.val ^ 2 * side (nn N1 X) (col N1 X) i.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have := side_val (n := mm M1) (by simp only [mm]; omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) j r
    have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inl j))) = side (mm M1) (fun k => (k : ℝ)) j.val 0 + (r.val : ℝ) * side (mm M1) (fun k => (k : ℝ)) j.val 1 +
        (r.val : ℝ) ^ 2 * side (mm M1) (fun k => (k : ℝ)) j.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inr c))) = val N1 M1 X C c t r := by
      simp only [TT, vec, val]; exact T_vec _ _ _
    rw [e]; exact ⟨h c, fun q => ⟨q, h⟩, fun q => q.1⟩

theorem cap_pos (hA : SysJ N1 M1 X C) (c : Kap ι N1 M1 X) : 0 < (cap N1 M1 X C c).la ∧ 0 < (cap N1 M1 X C c).mu := by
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
theorem hole (hA : SysJ N1 M1 X C) (d : {c : Ix0 // c.Ok N1 M1 X.card}) : ∃ t r : ℕ, t < nn N1 X ∧ (cap0 N1 M1 X d.1).F (col N1 X t) r < 0 := by
  have hg : Good N1 X := hA.hX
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

theorem vec_ne (hA : SysJ N1 M1 X C) {c c' : Kap ι N1 M1 X} {k : ℝ} (h : (cap N1 M1 X C c').vec = k • (cap N1 M1 X C c).vec) : c = c' := by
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

theorem known (hA : SysJ N1 M1 X C) (v v' : Vtx ι N1 M1 X) (h : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r v → Inc N1 M1 X C t r v') : v = v' := by
  have hn : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 3 ≤ mm M1 := by simp only [mm]; omega
  rcases v with i | j | c
  · -- v is a side of A
    rcases v' with i' | j' | c'
    · obtain ⟨r, o, -⟩ := col_free hA i 0 0
      obtain ⟨r', o', -⟩ := col_free hA (i + 1) 0 0
      have a : i = i' ∨ i = i' + 1 := h i r o (Or.inl rfl)
      have b : i + 1 = i' ∨ i + 1 = i' + 1 := h (i + 1) r' o' (Or.inr rfl)
      rcases a with a | a
      · rw [a]
      · rcases b with b | b
        · exfalso; rw [a] at b; exact two_ne hn i' b.symm
        · rw [add_right_cancel b]
    · exfalso
      obtain ⟨r, o, o1, o2⟩ := col_free hA i j' (j' + 1)
      have a : r = j' ∨ r = j' + 1 := h i r o (Or.inl rfl)
      rcases a with a | a
      · exact o1 a
      · exact o2 a
    · exfalso
      obtain ⟨r1, o1, -⟩ := col_free hA i 0 0
      obtain ⟨r2, o2, n2, -⟩ := col_free hA i r1 r1
      obtain ⟨r3, o3, n3, n3'⟩ := col_free hA i r1 r2
      have a1 : val N1 M1 X C c' i r1 = 0 := (h i r1 o1 (Or.inl rfl)).1
      have a2 : val N1 M1 X C c' i r2 = 0 := (h i r2 o2 (Or.inl rfl)).1
      have a3 : val N1 M1 X C c' i r3 = 0 := (h i r3 o3 (Or.inl rfl)).1
      simp only [val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (mm M1)}, a ≠ b → ((a.val : ℕ) : ℝ) ≠ ((b.val : ℕ) : ℝ) := fun k => by exact_mod_cast val_inj k
      exact quad3 (m := (cap N1 M1 X C c').mu) (c := (cap N1 M1 X C c').d) (k := (cap N1 M1 X C c').la * (col N1 X i.val - (cap N1 M1 X C c').c) ^ 2 - (cap N1 M1 X C c').rho)
        (cap_pos hA c').2.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a side of B
    rcases v' with i' | j' | c'
    · exfalso
      obtain ⟨t, o, o1, o2⟩ := row_free hA j i' (i' + 1)
      have a : t = i' ∨ t = i' + 1 := h t j o (Or.inl rfl)
      rcases a with a | a
      · exact o1 a
      · exact o2 a
    · obtain ⟨t, o, -⟩ := row_free hA j 0 0
      obtain ⟨t', o', -⟩ := row_free hA (j + 1) 0 0
      have a : j = j' ∨ j = j' + 1 := h t j o (Or.inl rfl)
      have b : j + 1 = j' ∨ j + 1 = j' + 1 := h t' (j + 1) o' (Or.inr rfl)
      rcases a with a | a
      · rw [a]
      · rcases b with b | b
        · exfalso; rw [a] at b; exact two_ne hm j' b.symm
        · rw [add_right_cancel b]
    · exfalso
      obtain ⟨t1, o1, -⟩ := row_free hA j 0 0
      obtain ⟨t2, o2, n2, -⟩ := row_free hA j t1 t1
      obtain ⟨t3, o3, n3, n3'⟩ := row_free hA j t1 t2
      have a1 : val N1 M1 X C c' t1 j = 0 := (h t1 j o1 (Or.inl rfl)).1
      have a2 : val N1 M1 X C c' t2 j = 0 := (h t2 j o2 (Or.inl rfl)).1
      have a3 : val N1 M1 X C c' t3 j = 0 := (h t3 j o3 (Or.inl rfl)).1
      simp only [val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (nn N1 X)}, a ≠ b → col N1 X a.val ≠ col N1 X b.val := fun {a b} k e =>
        val_inj k (col_inj hA.hX (ZMod.val_lt a) (ZMod.val_lt b) e)
      exact quad3 (m := (cap N1 M1 X C c').la) (c := (cap N1 M1 X C c').c) (k := (cap N1 M1 X C c').mu * ((j.val : ℝ) - (cap N1 M1 X C c').d) ^ 2 - (cap N1 M1 X C c').rho)
        (cap_pos hA c').1.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a cap
    have K : ∃ k : ℝ, vec N1 M1 X C v' = k • (cap N1 M1 X C c).vec := by
      refine kernel hA c _ (fun t r a => ?_)
      have o := rim_ok hA c t r a
      exact ((form_val hA o v').2).2 (h t r o a)
    obtain ⟨k, hk⟩ := K
    have z2 : ∀ (n : ℕ) (f : ℕ → ℝ) (i : ℕ), side n f i 2 ≠ 0 := by
      intro n f i; unfold side; split_ifs <;> simp
    rcases v' with i' | j' | c'
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 X C c).mu := congrFun hk 4
      have h2 : side (nn N1 X) (col N1 X) i'.val 2 = k * (cap N1 M1 X C c).la := congrFun hk 2
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).2.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 X C c).la := congrFun hk 2
      have h2 : side (mm M1) (fun k => (k : ℝ)) j'.val 2 = k * (cap N1 M1 X C c).mu := congrFun hk 4
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).1.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · rw [vec_ne hA hk]

/-- some valid cell is not a cell of the vertex v -/
theorem out (hA : SysJ N1 M1 X C) (v : Vtx ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r v := by
  rcases v with i | j | c
  · obtain ⟨t, o, h1, h2⟩ := row_free hA 0 i (i + 1)
    exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
  · obtain ⟨r, o, h1, h2⟩ := col_free hA 0 j (j + 1)
    exact ⟨0, r, o, fun h => h.elim h1 h2⟩
  · exact off hA c

theorem spans (hA : SysJ N1 M1 X C) : Submodule.span ℝ (Set.range (vec N1 M1 X C)) = ⊤ := by
  by_contra h
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  apply h1
  have z : ∀ v, φ (vec N1 M1 X C v) = 0 := fun v => h2 (Submodule.subset_span ⟨v, rfl⟩)
  have E : ∀ e : Fin 5 → ℝ, φ e = e 0 * φ (Pi.single 0 1) + e 1 * φ (Pi.single 1 1) + e 2 * φ (Pi.single 2 1) + e 3 * φ (Pi.single 3 1) + e 4 * φ (Pi.single 4 1) := by
    intro e
    have h5 : e = ∑ i : Fin 5, e i • (Pi.single i (1 : ℝ) : Fin 5 → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h5, map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_five]
  have A : ∀ t : ℕ, t + 1 < nn N1 X → col N1 X t * col N1 X (t + 1) * φ (Pi.single 0 1) - (col N1 X t + col N1 X (t + 1)) * φ (Pi.single 1 1) + φ (Pi.single 2 1) = 0 := by
    intro t ht
    have := z (.inl (t : ZMod (nn N1 X)))
    rw [E] at this
    simp only [vec, vt (by omega : t < nn N1 X), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
    linear_combination this
  have B : ∀ t : ℕ, t + 1 < mm M1 → (t : ℝ) * (t + 1) * φ (Pi.single 0 1) - (2 * t + 1) * φ (Pi.single 3 1) + φ (Pi.single 4 1) = 0 := by
    intro t ht
    have := z (.inr (.inl (t : ZMod (mm M1))))
    rw [E] at this
    simp only [vec, vr (by omega : t < mm M1), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
    push_cast at this
    linear_combination this
  have m0 := col_mono hA.hX (by omega : 0 < 1) (by simp only [nn]; omega)
  have m1 := col_mono hA.hX (by omega : 1 < 2) (by simp only [nn]; omega)
  have m2 := col_mono hA.hX (by omega : 2 < 3) (by simp only [nn]; omega)
  have a0 := A 0 (by simp only [nn]; omega)
  have a1 := A 1 (by simp only [nn]; omega)
  have a2 := A 2 (by simp only [nn]; omega)
  have b0 := B 0 (by simp only [mm]; omega)
  have b1 := B 1 (by simp only [mm]; omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  have c1 : col N1 X 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 X 2 - col N1 X 0) * (col N1 X 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a1 - a0
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have c2 : col N1 X 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 X 3 - col N1 X 1) * (col N1 X 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a2 - a1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d0 : φ (Pi.single 0 1) = 0 := by
    have : (col N1 X 2 - col N1 X 1) * φ (Pi.single 0 1) = 0 := by linear_combination c2 - c1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d1 : φ (Pi.single 1 1) = 0 := by rw [d0] at c1; linarith
  have d2 : φ (Pi.single 2 1) = 0 := by rw [d0, d1] at a0; linarith
  rw [d0] at b0 b1
  push_cast at b0 b1
  have d3 : φ (Pi.single 3 1) = 0 := by linarith
  have d4 : φ (Pi.single 4 1) = 0 := by linarith
  refine LinearMap.ext fun e => ?_
  rw [E, d0, d1, d2, d3, d4]; simp

end

end PT4.Face.J

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilies.Lay
public import Library.NumberFields.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
SysZ is PT4.Cls.Sys0 with I1 at the real points x >= N1 only, and I1z at each column of Cols N1 X and each integer row z >= M1. SysZ.ofOld: Sys0 gives SysZ. SysZ.layout: SysZ gives PT4.Arith.Layout. SysZ.exist: SysZ gives PT4.Arith.Exist (the points are a 4-polytope, the valid cells are faces, the heights are > 0, the coordinates are in each field that has the columns). SysZ.moreRows: for finitely many caps, a SysZ is a Sys0 for some larger number of rows; this number depends on the caps.

The system with the weaker condition gives the layout and the polytope facts.
Forms: the form of a valid cell is >= 0 at each vertex and 0 exactly at the vertices of the cell: for a vertex of the host this is the form_val of the host with no further cap; for a cap C i it is the definition of a valid cell (form). Heights: each vertex has a valid cell that it is not on (row, colu, off), so the sum of the forms is > 0 (vec_pos). A vertex v is known from its cells (known): if all cells of v are cells of v', the kernel statements of the layout give vec v' = k vec v, k > 0 by the heights. Two vertices of the host: then the cells of the host are the same and the `known` applies. A cap C i and a side: the entries 2 and 4 are > 0 and one of them is 0. A cap C i and a host cap: at a hole of C i the host cap is > 0 (SysK.free). Two caps C i, C j: at a hole of C i the cap C j is > 0 by I2. So the sum of the forms of the cells of v is 0 at v and > 0 at all other vertices (separate), and the points are a polytope in the chart given by the height form (Chart.mk, PU6.HPoly, poly_chart). The faces in a chart are the zero sets of the forms that are >= 0 (Chart.face). Coordinates: quotient of an entry by the height; the entries of C i divided by mu are in the field by the cap_L, used with more rows.

=== STATEMENTS
* SysZ, ofOld, moreRows, layout, known, Chart, mk, face, exist : The system PT4.Cls.Sys0 with the weaker condition is called `SysZ`. Each such system gives the layout (`SysZ.layout`) and the facts on its polytope (`SysZ.exist`): the points are a 4-polytope, the vertices at a valid cell are a face, and the coordinates are in each subfield of R that contains the columns. For finitely many caps such a system is a system with more rows; the number of rows depends on the caps (`SysZ.moreRows`).
* emb_or : Each vertex is a vertex of the host or a further cap
* form : The form of a valid cell at the vertices
* hole_mul : a positive multiple of a cap has the holes of the cap
* cap_host : a further cap is not a positive multiple of a vertex of the host
* separate : Forms that are ≥ 0 on all vectors and separate the vectors from g v have a sum that is 0 only at g v
* coord : The coordinates are in each field that contains the columns
-/

/-! # Facet families: system

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith

namespace PT4.Fg

/-! ## 1. The system -/
/-- THE SYSTEM WITH THE WEAKER CONDITION: `PT4.Cls.Sys0` with (I1) only at the real points x ≥ N1 and, for the rows z ≥ M1, at the columns and integer rows (`I1z`). -/
structure SysZ {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu ∧ 0 < (C i).rho
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x → 0 < (C i).F x z
  I1z : ∀ i, ∀ x ∈ Cols N1 X, ∀ z : ℕ, M1 ≤ z → 0 < (C i).F x z
  I2hole : ∀ i, ∃ x ∈ Cols N1 X, ∃ z : ℕ, z ≤ M1 ∧ (C i).F x z < 0
  I2 : ∀ i j, i ≠ j → ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z < 0 → 0 < (C j).F x z
  I3 : ∀ i, ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- THE OLD SYSTEM GIVES THE NEW ONE -/
theorem SysZ.ofOld (h : PT4.Cls.Sys0 N1 M1 X C) : SysZ N1 M1 X C :=
  ⟨h.hX, h.ell, fun i x z a => h.I1 i x z (Or.inl a), fun i x _ z a => h.I1 i x z (Or.inr (by exact_mod_cast a)), h.I2hole, h.I2, h.I3⟩

/-- one system of the new kind is a system of the old kind with more rows; the number of rows depends on the caps -/
theorem SysZ.moreRows [Finite ι] (h : SysZ N1 M1 X C) : ∃ M, M1 ≤ M ∧ PT4.Cls.Sys0 N1 M X C := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => (C i).d + ((C i).rho / (C i).mu + 1)).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt B
  have old : ∀ i x, x ∈ Cols N1 X → ∀ z : ℕ, (C i).F x z ≤ 0 → z ≤ M1 := fun i x hx z k => by
    by_contra q; exact absurd (h.I1z i x hx z (by omega)) (not_lt.2 k)
  refine ⟨max M1 M, le_max_left _ _, h.hX, h.ell, ?_, ?_, ?_, ?_⟩
  · rintro i x z (a | a)
    · exact h.I1 i x z a
    · obtain ⟨p1, p2, p3⟩ := h.ell i
      have b : (C i).d + ((C i).rho / (C i).mu + 1) ≤ B := hB ⟨i, rfl⟩
      have c : (M : ℝ) ≤ ((max M1 M : ℕ) : ℝ) := by exact_mod_cast le_max_right M1 M
      have q : 0 < (C i).rho / (C i).mu := div_pos p3 p2
      have q' : (C i).rho = (C i).mu * ((C i).rho / (C i).mu) := by field_simp
      have s : ((C i).rho / (C i).mu + 1) ^ 2 ≤ (z - (C i).d) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have s' := mul_le_mul_of_nonneg_left s p2.le
      show 0 < (C i).la * (x - (C i).c) ^ 2 + (C i).mu * (z - (C i).d) ^ 2 - (C i).rho
      nlinarith [mul_nonneg p1.le (sq_nonneg (x - (C i).c)), mul_pos p2 q]
  · intro i
    obtain ⟨x, hx, z, hz, k⟩ := h.I2hole i
    exact ⟨x, hx, z, hz.trans (le_max_left _ _), k⟩
  · exact fun i j ne x hx z _ k => h.I2 i j ne x hx z (old i x hx z k.le) k
  · exact fun i e he => h.I3 i e fun x hx z hz k => he x hx z (hz.trans (le_max_left _ _)) k

theorem SysZ.toK (h : SysZ N1 M1 X C) : SysK N1 M1 X C fun _ => True := by
  refine ⟨h.hX, fun i => ⟨(h.ell i).1, (h.ell i).2.1⟩, h.I1, h.I1z, fun i j x hx z hz k => ?_, fun i _ => h.I3 i⟩
  by_contra q
  by_cases e : j = i
  · rw [e, k] at q; exact q le_rfl
  · have := h.I2 j i e x hx z hz (not_le.1 q)
    rw [k] at this; exact lt_irrefl _ this

theorem SysZ.layout (h : SysZ N1 M1 X C) : Layout N1 M1 X C :=
  let L := layoutK h.toK
  ⟨L.mono, L.mem, L.surj, L.rim_ok, L.off, L.row, L.colu, L.dom, L.dom', L.conn, fun c => L.ker c (by rcases c with i | d <;> trivial), L.ok1,
    L.capD, L.capX, L.capD', L.capX', L.capL1, L.capL2, L.capL3⟩

/-! ## 2. The host without further caps, and its place in the polytope -/
theorem host (hg : Good N1 X) : PT4.Cls.Sys0 N1 M1 X noc :=
  ⟨hg, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

/-- the vertices of the host as vertices of the polytope -/
def emb {A B D ι : Type} : A ⊕ B ⊕ (Empty ⊕ D) → A ⊕ B ⊕ (ι ⊕ D)
  | .inl a => .inl a
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr (.inl e)) => e.elim
  | .inr (.inr (.inr d)) => .inr (.inr (.inr d))

/-- each vertex is a vertex of the host or a further cap -/
theorem emb_or {A B D ι : Type} (v : A ⊕ B ⊕ (ι ⊕ D)) : (∃ a, v = emb a) ∨ ∃ i, v = .inr (.inr (.inl i)) := by
  rcases v with a | b | i | d
  · exact Or.inl ⟨.inl a, rfl⟩
  · exact Or.inl ⟨.inr (.inl b), rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨.inr (.inr (.inr d)), rfl⟩

theorem vec_emb (a : Vtx Empty N1 M1 X) : vec N1 M1 X C (emb a) = vec N1 M1 X noc a := by
  rcases a with i | j | e | d
  · rfl
  · rfl
  · exact e.elim
  · rfl

theorem inc_emb (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (a : Vtx Empty N1 M1 X) : Inc N1 M1 X C t r (emb a) ↔ Inc N1 M1 X noc t r a := by
  rcases a with i | j | e | d
  · exact Iff.rfl
  · exact Iff.rfl
  · exact e.elim
  · exact Iff.rfl

theorem ok_host {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (o : ok N1 M1 X C t r) : ok N1 M1 X noc t r := by
  rintro (e | d)
  · exact e.elim
  · exact o (.inr d)

/-- the form of a valid cell at the vertices -/
theorem SysZ.form (h : SysZ N1 M1 X C) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (o : ok N1 M1 X C t r) (v : Vtx ι N1 M1 X) :
    0 ≤ TT N1 M1 X t r (vec N1 M1 X C v) ∧ (TT N1 M1 X t r (vec N1 M1 X C v) = 0 ↔ Inc N1 M1 X C t r v) := by
  rcases emb_or v with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · rw [vec_emb, inc_emb]; exact PT4.Cls.form_val (host h.hX) (ok_host o) a
  · have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inr (.inl i)))) = PT4.Arith.val N1 M1 X C (.inl i) t r := T_vec _ _ _
    rw [e]; exact ⟨o (.inl i), Iff.rfl⟩

/-! ## 3. The heights -/
theorem SysZ.vec_pos (h : SysZ N1 M1 X C) (v : Vtx ι N1 M1 X) : 0 < hgt N1 M1 X C (vec N1 M1 X C v) := by
  have L := h.layout
  obtain ⟨t, r, o, k⟩ : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r v := by
    rcases v with i | j | c
    · obtain ⟨t, o, a, b⟩ := L.row 0 i (i + 1); exact ⟨t, 0, o, not_or.2 ⟨a, b⟩⟩
    · obtain ⟨r, o, a, b⟩ := L.colu 0 j (j + 1); exact ⟨0, r, o, not_or.2 ⟨a, b⟩⟩
    · exact L.off c
  exact hgt_pos (fun t r q => (h.form q v).1) ⟨t, r, o, lt_of_le_of_ne (h.form o v).1 fun e => k ((h.form o v).2.1 e.symm)⟩

theorem SysZ.unit_pos (h : SysZ N1 M1 X C) : 0 < hgt N1 M1 X C (Pi.single 0 1) := by
  have e : ∀ t r, TT N1 M1 X t r (Pi.single 0 1) = 1 := fun t r => by simp [TT, PT4.Red.T]
  obtain ⟨t, o, -⟩ := h.layout.row 0 0 0
  exact hgt_pos (fun t r _ => by rw [e]; exact zero_le_one) ⟨t, 0, o, by rw [e]; exact one_pos⟩

/-! ## 4. A vertex is known from its facets -/
/-- a positive multiple of a cap has the holes of the cap -/
theorem hole_mul {w w' : Ell} {k : ℝ} (hk : 0 < k) (e : w'.vec = k • w.vec) {x z : ℝ} (n : w.F x z < 0) : w'.F x z < 0 := by
  rw [← T_vec, ← TL_apply] at n ⊢
  rw [e, map_smul]
  exact mul_neg_of_pos_of_neg hk n

theorem col_at (hg : Good N1 X) {x : ℝ} (hx : x ∈ Cols N1 X) : ∃ t, t < nn N1 X ∧ col N1 X t = x := col_surj hg (hx.imp_right fun ⟨a, a1, a2⟩ => ⟨a, by omega, a2⟩)

/-- a further cap is not a positive multiple of a vertex of the host -/
theorem SysZ.cap_host (h : SysZ N1 M1 X C) (i : ι) (a : Vtx Empty N1 M1 X) {k : ℝ} (hk : 0 < k) : vec N1 M1 X noc a ≠ k • (C i).vec := by
  intro e
  obtain ⟨p1, p2, -⟩ := h.ell i
  rcases a with t | r | c | d
  · have : (0 : ℝ) = k * (C i).mu := congrFun e 4
    exact (mul_pos hk p2).ne this
  · have : (0 : ℝ) = k * (C i).la := congrFun e 2
    exact (mul_pos hk p1).ne this
  · exact c.elim
  · obtain ⟨x, hx, z, -, n⟩ := h.I2hole i
    obtain ⟨t, ht, rfl⟩ := col_at h.hX hx
    have q := h.toK.free i d ht z n.le
    exact lt_asymm q (hole_mul hk e n)

theorem SysZ.known (h : SysZ N1 M1 X C) (v v' : Vtx ι N1 M1 X) (H : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r v → Inc N1 M1 X C t r v') : v = v' := by
  have L := h.layout
  have Z : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r v → TT N1 M1 X t r (vec N1 M1 X C v') = 0 := fun t r o k => (h.form o v').2.2 (H t r o k)
  obtain ⟨k, e⟩ : ∃ k : ℝ, vec N1 M1 X C v' = k • vec N1 M1 X C v := by
    rcases v with i | j | c
    · exact puKerV L i _ Z
    · exact puKerU L j _ Z
    · exact L.ker c _ fun t r a => Z t r (L.rim_ok c t r a) a
  have hk : 0 < k := by
    have a := h.vec_pos v'
    rw [e, puHgtSmul] at a
    exact (mul_pos_iff_of_pos_right (h.vec_pos v)).1 a
  have e' : vec N1 M1 X C v = k⁻¹ • vec N1 M1 X C v' := by rw [e, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rcases emb_or v with ⟨a, rfl⟩ | ⟨i, rfl⟩ <;> rcases emb_or v' with ⟨a', rfl⟩ | ⟨j, rfl⟩
  · rw [vec_emb, vec_emb] at e
    refine congrArg _ (PT4.Cls.known (host (M1 := M1) h.hX) a a' fun t r o q => ?_)
    have q' := (PT4.Cls.form_val (host h.hX) o a).2.2 q
    refine (PT4.Cls.form_val (host h.hX) o a').2.1 ?_
    rw [e]
    have := (TL (pt (col N1 X t.val)) (pt (r.val : ℝ))).map_smul k (vec N1 M1 X noc a)
    rw [TL_apply, TL_apply] at this
    exact this.trans (by rw [show PT4.Red.T _ _ (vec N1 M1 X noc a) = 0 from q', smul_zero])
  · rw [vec_emb] at e'; exact absurd e' (h.cap_host j a (inv_pos.2 hk))
  · rw [vec_emb] at e; exact absurd e (h.cap_host i a' hk)
  · by_contra ne
    obtain ⟨x, hx, z, hz, n⟩ := h.I2hole i
    have p := h.I2 i j (fun q => ne (by rw [q])) x hx z hz n
    exact lt_asymm p (hole_mul hk e n)

/-! ## 5. Two facts of linear algebra -/
/-- forms that are ≥ 0 on all vectors and separate the vectors from g v have a sum that is 0 only at g v -/
theorem separate {V J : Type} [Fintype J] {E : Type} [AddCommGroup E] [Module ℝ E] (g : V → E) (f : J → Dual ℝ E) (P : J → Prop) (h0 : ∀ j, P j → ∀ v, 0 ≤ f j (g v)) (v : V)
    (h1 : ∀ j, P j → f j (g v) = 0) (h2 : ∀ v', v' ≠ v → ∃ j, P j ∧ f j (g v') ≠ 0) : ∃ H : Dual ℝ E, H (g v) = 0 ∧ ∀ v', v' ≠ v → 0 < H (g v') := by
  classical
  refine ⟨∑ j, if P j then f j else 0, ?_, fun v' ne => ?_⟩
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with p
    · exact h1 j p
    · rfl
  · obtain ⟨j, p, q⟩ := h2 v' ne
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · split_ifs with p
      · exact h0 j p v'
      · exact le_rfl
    · rw [ite_eq_left p]; exact lt_of_le_of_ne (h0 j p v') q.symm

/-- the points P are the vectors g, up to positive factors, in one linear chart -/
def Chart {V : Type} (g : V → Fin 5 → ℝ) (P : V → Fin 4 → ℝ) : Prop :=
  ∃ (θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (ρ : V → ℝ), ∀ v, 0 < ρ v ∧ g v = ρ v • θ ((1 : ℝ), P v)

theorem Chart.mk {V : Type} {g : V → Fin 5 → ℝ} (φ : Dual ℝ (Fin 5 → ℝ)) (h0 : 0 < φ (Pi.single 0 1)) (h : ∀ v, 0 < φ (g v)) : Chart g fun v k => g v k.succ / φ (g v) := by
  let ψ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ × (Fin 4 → ℝ) := φ.prod (LinearMap.funLeft ℝ ℝ Fin.succ)
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have a : φ e = 0 := congrArg Prod.fst he
    have b : ∀ k : Fin 4, e k.succ = 0 := fun k => congrFun (congrArg Prod.snd he) k
    have c : e = e 0 • Pi.single 0 1 := by
      ext i
      refine Fin.cases (by simp) (fun k => by rw [b k]; simp) i
    rw [c, map_smul, smul_eq_mul] at a
    rw [c, (mul_eq_zero.1 a).resolve_right h0.ne', zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq ψ inj (by simp [Module.finrank_prod])).symm, fun v => φ (g v), fun v => ⟨h v, ?_⟩⟩
  rw [← map_smul, LinearEquiv.eq_symm_apply]
  refine Prod.ext (mul_one _).symm (funext fun k => ?_)
  show g v k.succ = φ (g v) * (g v k.succ / φ (g v))
  rw [mul_div_cancel₀ _ (h v).ne']

/-- the faces in a chart: the zero sets of the forms that are ≥ 0 on the vectors -/
theorem Chart.face {V : Type} {g : V → Fin 5 → ℝ} {P : V → Fin 4 → ℝ} (h : Chart g P) (Z : Set V) :
    PU6.IsFace P Z ↔ ∃ φ : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ (g v)) ∧ Z = {v | φ (g v) = 0} := by
  obtain ⟨θ, ρ, hr⟩ := h
  constructor
  · rintro ⟨b, a, h1, h2⟩
    have key : ∀ v, (puLin4 b a ∘ₗ θ.symm.toLinearMap) (g v) = ρ v * (b + ∑ k, a k * P v k) := fun v => by
      rw [(hr v).2, map_smul, smul_eq_mul]
      congr 1
      show puLin4 b a (θ.symm (θ (1, P v))) = _
      rw [θ.symm_apply_apply]
      show b * 1 + _ = _
      rw [mul_one]
    refine ⟨puLin4 b a ∘ₗ θ.symm.toLinearMap, fun v => by rw [key]; exact mul_nonneg (hr v).1.le (h1 v), h2.trans (Set.ext fun v => ?_)⟩
    show _ = 0 ↔ _ = 0
    rw [key, mul_eq_zero]
    exact ⟨Or.inr, fun k => k.resolve_left (hr v).1.ne'⟩
  · rintro ⟨φ, h1, h2⟩
    have key : ∀ v, φ (g v) = ρ v * ((φ ∘ₗ θ.toLinearMap) (1, 0) + ∑ k, (φ ∘ₗ θ.toLinearMap) (0, Pi.single k 1) * P v k) := fun v => by
      rw [← form_at]
      conv_lhs => rw [(hr v).2, map_smul, smul_eq_mul]
      rfl
    refine ⟨(φ ∘ₗ θ.toLinearMap) (1, 0), fun k => (φ ∘ₗ θ.toLinearMap) (0, Pi.single k 1), fun v => ?_, h2.trans (Set.ext fun v => ?_)⟩
    · have := h1 v
      rw [key] at this
      exact (mul_nonneg_iff_of_pos_left (hr v).1).1 this
    · show _ = 0 ↔ _ = 0
      rw [key, mul_eq_zero]
      exact ⟨fun k => k.resolve_left (hr v).1.ne', Or.inr⟩

/-! ## 6. The polytope -/
theorem SysZ.chart (h : SysZ N1 M1 X C) : Chart (vec N1 M1 X C) (pol N1 M1 X C) := by
  have := Chart.mk (g := vec N1 M1 X C) (hL N1 M1 X C) (by rw [hL_apply]; exact h.unit_pos) fun v => by rw [hL_apply]; exact h.vec_pos v
  simp only [hL_apply] at this
  exact this

theorem SysZ.hpoly (h : SysZ N1 M1 X C) : PU6.HPoly (vec N1 M1 X C) where
  span := by
    rw [eq_top_iff, ← PT4.Cls.spans (host (M1 := M1) h.hX)]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨emb a, vec_emb a⟩
  pos := ⟨hL N1 M1 X C, fun v => by rw [hL_apply]; exact h.vec_pos v⟩
  vert := fun v => by
    refine separate (J := ZMod (nn N1 X) × ZMod (mm M1)) (vec N1 M1 X C) (fun p => TL (pt (col N1 X p.1.val)) (pt (p.2.val : ℝ))) (fun p => ok N1 M1 X C p.1 p.2 ∧ Inc N1 M1 X C p.1 p.2 v)
      (fun p o w => (h.form o.1 w).1) v (fun p o => (h.form o.1 v).2.2 o.2) fun v' ne => ?_
    by_contra k
    push Not at k
    exact ne (h.known v v' fun t r o i => (h.form o v').2.1 (k (t, r) ⟨o, i⟩)).symm

/-- the coordinates are in each field that contains the columns -/
theorem SysZ.coord [Finite ι] (h : SysZ N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (v : Vtx ι N1 M1 X) (j : Fin 4) : pol N1 M1 X C v j ∈ L := by
  classical
  have hE := host (M1 := M1) h.hX
  have hH : ∀ {e : Fin 5 → ℝ}, (∀ j, e j ∈ L) → hgt N1 M1 X C e ∈ L := fun he => by
    unfold hgt
    refine sum_mem fun t _ => sum_mem fun r _ => ?_
    split_ifs
    · exact PT4.Cls.TT_L hE L hX t r he
    · exact L.zero_mem
  obtain ⟨m, u, hm, e, hu⟩ : ∃ (m : ℝ) (u : Fin 5 → ℝ), m ≠ 0 ∧ vec N1 M1 X C v = m • u ∧ ∀ j, u j ∈ L := by
    have capL : ∀ w : Ell, 0 < w.mu → (∀ j, w.vec j / w.mu ∈ L) → ∃ (m : ℝ) (u : Fin 5 → ℝ), m ≠ 0 ∧ w.vec = m • u ∧ ∀ j, u j ∈ L := fun w p q =>
      ⟨w.mu, fun j => w.vec j / w.mu, p.ne', funext fun j => (mul_div_cancel₀ _ p.ne').symm, q⟩
    rcases v with i | r | i | d
    · have s := fun k => side_mem L (f := col N1 X) (fun t ht => PT4.Cls.col_L hE L hX ht) (ZMod.val_lt i) k
      refine ⟨1, _, one_ne_zero, (one_smul _ _).symm, fun k => ?_⟩
      fin_cases k
      exacts [s 0, s 1, s 2, L.zero_mem, L.zero_mem]
    · have s := fun k => side_mem L (n := mm M1) (f := fun k => (k : ℝ)) (fun t _ => natCast_mem L t) (ZMod.val_lt r) k
      refine ⟨1, _, one_ne_zero, (one_smul _ _).symm, fun k => ?_⟩
      fin_cases k
      exacts [s 0, L.zero_mem, L.zero_mem, s 1, s 2]
    · obtain ⟨M, -, S⟩ := h.moreRows
      exact capL (C i) (h.ell i).2.1 (PT4.Cls.cap_L S L hX (.inl i))
    · exact capL (cap0 N1 M1 X d.1) (PT4.Cls.cap_pos hE (.inr d)).2 (PT4.Cls.cap_L hE L hX (.inr d))
  unfold pol
  rw [e, puHgtSmul, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hm]
  exact L.div_mem (hu _) (hH hu)

theorem SysZ.exist [Finite ι] (h : SysZ N1 M1 X C) : Exist N1 M1 X C where
  poly := by
    have := Fintype.ofFinite (Vtx ι N1 M1 X)
    obtain ⟨θ, ρ, k⟩ := h.chart
    exact poly_chart θ _ h.hpoly _ ρ (fun v => (k v).1) fun v => (k v).2
  face := fun t r o => (h.chart.face _).2 ⟨TL (pt (col N1 X t.val)) (pt (r.val : ℝ)), fun v => (h.form o v).1, Set.ext fun v => (h.form o v).2.symm⟩
  pos := h.vec_pos
  coord := h.coord

end

end PT4.Fg

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Tables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`TabR η a`: rows Fin 3 + mu (any finite mu), D columns.

Tables of the cuts in every dimension with any number of rows.
The start vectors are (10 - t, 1 + t^2, 1, .., 1), now with different places t in (0, 1] for the rows; the general position is a finite number of determinants, each one a monic polynomial along a line of tables. The size of the determinants is at most the number of rows.

Notes on the statements. One proof for all D and all numbers of rows; no table of cases, no cited theorem. The curve (t, 1/t, t^2) of d = 4 is not used here.

=== STATEMENTS
* TabR, tab_open : Tables of the cuts, any dimension D >= 2, any finite number of further rows: there are a non-empty open set of tables and one number eta > 0 such that `TabR eta` holds for all of them (`tab_open`).
* embR : The names of a finite set as a list without gaps
-/

/-! # Facet family dim: table

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm

open PT4.Dm.Ct (dns)

variable {D : ℕ} {μ : Type} [Fintype μ]

/-- the places of the rows, in (0, 1] -/
noncomputable def pl (μ : Type) [Fintype μ] (r : Fin 3 ⊕ μ) : ℝ := (((Fintype.equivFin (Fin 3 ⊕ μ) r : ℕ) : ℝ) + 1) / Fintype.card (Fin 3 ⊕ μ)

theorem pl_bd (r : Fin 3 ⊕ μ) : 0 < pl μ r ∧ pl μ r ≤ 1 := by
  have h : (((Fintype.equivFin (Fin 3 ⊕ μ) r : ℕ) : ℝ) + 1) ≤ Fintype.card (Fin 3 ⊕ μ) := by exact_mod_cast (Fintype.equivFin (Fin 3 ⊕ μ) r).2
  have h0 : (0 : ℝ) < ((Fintype.equivFin (Fin 3 ⊕ μ) r : ℕ) : ℝ) + 1 := by positivity
  exact ⟨div_pos h0 (h0.trans_le h), (div_le_one (h0.trans_le h)).2 h⟩

theorem pl_inj : Function.Injective (pl μ) := fun r r' h => by
  have c : (0 : ℝ) < Fintype.card (Fin 3 ⊕ μ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨(.inl 0 : Fin 3 ⊕ μ)⟩
  have h1 := (div_left_inj' c.ne').1 h
  exact (Fintype.equivFin (Fin 3 ⊕ μ)).injective (Fin.ext (by exact_mod_cast add_right_cancel h1))

/-- the start table -/
noncomputable def bs (μ : Type) [Fintype μ] (D : ℕ) : (Fin 3 ⊕ μ) → Fin D → ℝ := fun r s => if s.1 = 0 then 10 - pl μ r else if s.1 = 1 then 1 + pl μ r ^ 2 else 1

/-- the facet points -/
noncomputable def wt (μ : Type) [Fintype μ] (D : ℕ) : (Fin 3 ⊕ μ) → Fin D → ℝ := fun r s => if s.1 = 0 then 2 * pl μ r else 1

theorem wt_pos (r s) : 0 < wt μ D r s := by have := (pl_bd r).1; unfold wt; split_ifs <;> linarith

theorem bs_lo (r : (Fin 3 ⊕ μ)) (s) : 4 / 5 < bs μ D r s := by
  have := pl_bd r
  unfold bs; split_ifs
  · linarith
  · nlinarith [sq_nonneg (pl μ r)]
  · norm_num

theorem bs_fac (hD : 2 ≤ D) {r r' : (Fin 3 ⊕ μ)} (h : r' ≠ r) : ∑ s, bs μ D r s * wt μ D r s < ∑ s, bs μ D r' s * wt μ D r s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have ne : pl μ r' - pl μ r ≠ 0 := sub_ne_zero.2 fun e => h (pl_inj e)
  have : 0 < (pl μ r' - pl μ r) ^ 2 := by positivity
  simp only [Fin.sum_univ_succ, bs, wt, Fin.val_zero, Fin.val_succ, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_eq_right]
  nlinarith

/-- the matrix (I1) -/
def M1 {p : ℕ} (ρ : Fin p ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D) (α : (Fin 3 ⊕ μ) → Fin D → ℝ) : Matrix (Fin p) (Fin p) ℝ := fun i j => α (ρ i) (κ j)

/-- the matrix (I2) with right sides b -/
def M2 {p : ℕ} (ρ : Fin (p + 1) ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D) (α : (Fin 3 ⊕ μ) → Fin D → ℝ) (b : (Fin 3 ⊕ μ) → ℝ) : Matrix (Fin p) (Fin p) ℝ := fun i j => b (ρ 0) * α (ρ i.succ) (κ j) - b (ρ i.succ) * α (ρ 0) (κ j)

theorem M1_dense {p : ℕ} (ρ : Fin p ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D) : Dense {α | (M1 ρ κ α).det ≠ 0} := by
  classical
  refine dns (M1 ρ κ) (fun r s => if ∃ i, ρ i = r ∧ κ i = s then 1 else 0) fun α t => ?_
  ext i j
  have : (∃ k, ρ k = ρ i ∧ κ k = κ j) ↔ i = j := ⟨fun ⟨k, h1, h2⟩ => (ρ.injective h1).symm.trans (κ.injective h2), fun h => ⟨i, rfl, by rw [h]⟩⟩
  simp only [M1, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, this]

theorem M2_dense {p : ℕ} (ρ : Fin (p + 1) ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D) : Dense {α | (M2 ρ κ α 1).det ≠ 0} := by
  classical
  refine dns (fun α => M2 ρ κ α 1) (fun r s => if ∃ i : Fin p, ρ i.succ = r ∧ κ i = s then 1 else 0) fun α t => ?_
  ext i j
  have h1 : (∃ k : Fin p, ρ k.succ = ρ i.succ ∧ κ k = κ j) ↔ i = j := ⟨fun ⟨k, h1, h2⟩ => (Fin.succ_injective _ (ρ.injective h1)).symm.trans (κ.injective h2), fun h => ⟨i, rfl, by rw [h]⟩⟩
  have h2 : ¬ ∃ k : Fin p, ρ k.succ = ρ 0 ∧ κ k = κ j := fun ⟨k, h, _⟩ => Fin.succ_ne_zero k (ρ.injective h)
  simp only [M2, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h1, h2, Pi.one_apply, ite_false, smul_eq_mul]
  ring

theorem dt_dense (s : Fin D) : Dense {α : (Fin 3 ⊕ μ) → Fin D → ℝ | α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0} := by
  classical
  have := dns (n := Unit) (fun (α : (Fin 3 ⊕ μ) → Fin D → ℝ) (_ _ : Unit) => α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s) (fun r s' => if r = .inl 0 ∧ s' = s then 1 else 0) fun α t => by
    ext i j
    show _ = (α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s) + t * (1 : Matrix Unit Unit ℝ) i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    simp; ring
  have e : ∀ α : (Fin 3 ⊕ μ) → Fin D → ℝ, Matrix.det (fun (_ _ : Unit) => α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s) = α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s := fun α => Matrix.det_unique _
  simpa only [e] using this

/-- all conditions at (a, b) -/
structure Cn (α : (Fin 3 ⊕ μ) → Fin D → ℝ) (b : (Fin 3 ⊕ μ) → ℝ) : Prop where
  lo : ∀ r s, 4 / 5 < α r s
  fa : ∀ r r', r' ≠ r → ∑ s, α r s * wt μ D r s < ∑ s, α r' s * wt μ D r s
  i1 : ∀ (p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1)) (ρ : Fin p ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D), (M1 ρ κ α).det ≠ 0
  i2 : ∀ (p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1)) (ρ : Fin (p + 1) ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D), (M2 ρ κ α b).det ≠ 0
  dt : ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0
  b0 : ∀ r, 0 < b r

theorem cn_open {α0 : (Fin 3 ⊕ μ) → Fin D → ℝ} {b0 : (Fin 3 ⊕ μ) → ℝ} (h : Cn α0 b0) : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), Cn x.1 x.2 := by
  have ca : ∀ r s, Continuous fun x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) => x.1 r s := fun r s => by fun_prop
  have cb : ∀ r, Continuous fun x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) => x.2 r := fun r => by fun_prop
  have e1 : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), ∀ r s, 4 / 5 < x.1 r s :=
    eventually_all.2 fun r => eventually_all.2 fun s => continuousAt_const.eventually_lt (ca r s).continuousAt (h.lo r s)
  have e2 : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), ∀ r r', r' ≠ r → ∑ s, x.1 r s * wt μ D r s < ∑ s, x.1 r' s * wt μ D r s := by
    refine eventually_all.2 fun r => eventually_all.2 fun r' => ?_
    by_cases k : r' = r
    · exact Eventually.of_forall fun _ q => absurd k q
    · exact (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (h.fa r r' k)).mono fun _ q _ => q
  have e3 : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), ∀ (p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1)) (ρ : Fin p ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D), (M1 ρ κ x.1).det ≠ 0 :=
    eventually_all.2 fun p => eventually_all.2 fun ρ => eventually_all.2 fun κ => by
      have : Continuous fun x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) => M1 ρ κ x.1 := continuous_matrix fun i j => ca _ _
      exact this.matrix_det.continuousAt.eventually_ne (h.i1 p ρ κ)
  have e4 : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), ∀ (p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1)) (ρ : Fin (p + 1) ↪ (Fin 3 ⊕ μ)) (κ : Fin p ↪ Fin D), (M2 ρ κ x.1 x.2).det ≠ 0 :=
    eventually_all.2 fun p => eventually_all.2 fun ρ => eventually_all.2 fun κ => by
      have : Continuous fun x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) => M2 ρ κ x.1 x.2 := continuous_matrix fun i j => ((cb _).mul (ca _ _)).sub ((cb _).mul (ca _ _))
      exact this.matrix_det.continuousAt.eventually_ne (h.i2 p ρ κ)
  have e5 : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), ∀ s, x.1 (.inl 0) s - 2 * x.1 (.inl 1) s + x.1 (.inl 2) s ≠ 0 :=
    eventually_all.2 fun s => ContinuousAt.eventually_ne (g := fun x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) => x.1 (.inl 0) s - 2 * x.1 (.inl 1) s + x.1 (.inl 2) s) (by fun_prop) (h.dt s)
  have e6 : ∀ᶠ x : ((Fin 3 ⊕ μ) → Fin D → ℝ) × ((Fin 3 ⊕ μ) → ℝ) in 𝓝 (α0, b0), ∀ r, 0 < x.2 r :=
    eventually_all.2 fun r => continuousAt_const.eventually_lt (cb r).continuousAt (h.b0 r)
  filter_upwards [e1, e2, e3, e4, e5, e6] with x h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- the conditions hold somewhere -/
theorem cn_ex (hD : 2 ≤ D) : ∃ α : (Fin 3 ⊕ μ) → Fin D → ℝ, Cn α 1 := by
  have o1 : ∀ (p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1)) (x : (Fin p ↪ (Fin 3 ⊕ μ)) × (Fin p ↪ Fin D)), IsOpen {α | (M1 x.1 x.2 α).det ≠ 0} := fun p x => by
    have : Continuous (M1 x.1 x.2) := continuous_matrix fun i j => by unfold M1; fun_prop
    exact isOpen_ne_fun this.matrix_det continuous_const
  have o2 : ∀ (p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1)) (x : (Fin (p + 1) ↪ (Fin 3 ⊕ μ)) × (Fin p ↪ Fin D)), IsOpen {α | (M2 x.1 x.2 α 1).det ≠ 0} := fun p x => by
    have : Continuous fun α => M2 x.1 x.2 α 1 := continuous_matrix fun i j => by unfold M2; fun_prop
    exact isOpen_ne_fun this.matrix_det continuous_const
  have o3 : ∀ s : Fin D, IsOpen {α : (Fin 3 ⊕ μ) → Fin D → ℝ | α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0} := fun s => isOpen_ne_fun (by fun_prop) continuous_const
  have d1 := dense_iInter_of_isOpen (f := fun p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1) => ⋂ x : (Fin p ↪ (Fin 3 ⊕ μ)) × (Fin p ↪ Fin D), {α | (M1 x.1 x.2 α).det ≠ 0}) (fun p => isOpen_iInter_of_finite (o1 p)) fun p => dense_iInter_of_isOpen (o1 p) fun x => M1_dense _ _
  have d2 := dense_iInter_of_isOpen (f := fun p : Fin (Fintype.card (Fin 3 ⊕ μ) + 1) => ⋂ x : (Fin (p + 1) ↪ (Fin 3 ⊕ μ)) × (Fin p ↪ Fin D), {α | (M2 x.1 x.2 α 1).det ≠ 0}) (fun p => isOpen_iInter_of_finite (o2 p)) fun p => dense_iInter_of_isOpen (o2 p) fun x => M2_dense _ _
  have d3 := dense_iInter_of_isOpen o3 dt_dense
  have q1 := isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite (o1 p)
  have q2 := isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite (o2 p)
  have dd := (d1.inter_of_isOpen_left d2 q1).inter_of_isOpen_left d3 (q1.inter q2)
  have o4 : IsOpen ({α : (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ r s, 4 / 5 < α r s} ∩ {α | ∀ r r', r' ≠ r → ∑ s, α r s * wt μ D r s < ∑ s, α r' s * wt μ D r s}) := by
    refine IsOpen.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (by fun_prop)
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun r' => isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨α, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := dd.inter_open_nonempty _ o4 ⟨bs μ D, bs_lo, fun r r' h => bs_fac hD h⟩
  exact ⟨α, h1, h2, fun p ρ κ => Set.mem_iInter.1 (Set.mem_iInter.1 h3 p) (ρ, κ), fun p ρ κ => Set.mem_iInter.1 (Set.mem_iInter.1 h4 p) (ρ, κ), fun s => Set.mem_iInter.1 h5 s, fun r => one_pos⟩

theorem emb {ρ : Type} {p : ℕ} (S : Finset ρ) (h : p ≤ S.card) : ∃ f : Fin p ↪ ρ, ∀ i, f i ∈ S :=
  ⟨(Fin.castLEEmb h).trans (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)), fun i => (S.equivFin.symm (Fin.castLE h i)).2⟩

/-- the names of a finite set as a list without gaps -/
theorem embR {ρ : Type} (S : Finset ρ) : ∃ f : Fin S.card ↪ ρ, (∀ i, f i ∈ S) ∧ Set.range f = S :=
  ⟨S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _), fun i => (S.equivFin.symm i).2, by
    ext r; constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hr; exact ⟨S.equivFin ⟨r, hr⟩, by simp⟩⟩

/-- what the cuts use of the numbers a^r_s, rows Fin 3 + mu, columns 1..D -/
structure TabR (η : ℝ) (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop where
  d0 : 0 < η
  d1 : η ≤ 1 / 1000
  lo : ∀ r s, 4 / 5 ≤ α r s
  four : ∀ (z : Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ), (∀ s, 0 ≤ z s) → (∀ r, |b r - 1| ≤ η) → (∀ r, b r ≤ ∑ s, α r s * z s) →
    ∀ (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)), (∀ s ∈ X, z s = 0) → (∀ r ∈ Y, ∑ s, α r s * z s = b r) → X.card + Y.card ≤ D
  gp : ∀ (M : Finset (Fin D)) (R : Finset (Fin 3 ⊕ μ)) (c : Fin 3 ⊕ μ → ℝ), R.card ≤ M.card → (∀ r, r ∉ R → c r = 0) → (∀ s ∈ M, ∑ r, c r * α r s = 0) → ∀ r, c r = 0
  fac : ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s
  dt : ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0

/-- the conditions give the table -/
theorem Cn.tab (hD : 2 ≤ D) {α : Fin 3 ⊕ μ → Fin D → ℝ} {η : ℝ} (h : ∀ b : Fin 3 ⊕ μ → ℝ, (∀ r, |b r - 1| ≤ η) → Cn α b) (η0 : 0 < η) (η1 : η ≤ 1 / 1000) : TabR η α := by
  classical
  have h1 := h 1 fun r => by simpa using η0.le
  refine ⟨η0, η1, fun r s => (h1.lo r s).le, ?_, ?_, ?_, h1.dt⟩
  · intro z b z0 hb hr X R hX hR
    have hc := h b hb
    by_contra k
    push Not at k
    set Z := Finset.univ.filter fun s => z s = 0 with hZ
    have XZ : X.card ≤ Z.card := Finset.card_le_card fun s hs => by rw [hZ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hX s hs⟩
    have cZ : Z.card + Zᶜ.card = D := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    have c4 : R.card ≤ Fintype.card (Fin 3 ⊕ μ) := Finset.card_le_univ R
    obtain ⟨ρ, hρ⟩ := emb (p := Zᶜ.card + 1) R (by omega)
    obtain ⟨m, -, hm⟩ := embR Zᶜ
    have hμ : ∀ s, s ∉ Set.range m → z s = 0 := fun s hs => by
      rw [hm] at hs
      by_contra q; exact hs (by simp [hZ, q])
    have sm : ∀ r, ∑ j, α r (m j) * z (m j) = ∑ s, α r s * z s := fun r => Fintype.sum_of_injective m m.injective _ _ (fun s hs => by rw [hμ s hs, mul_zero]) fun _ => rfl
    have ti : ∀ i, ∑ j, α (ρ i) (m j) * z (m j) = b (ρ i) := fun i => by rw [sm]; exact hR _ (hρ i)
    have v0 : (fun j => z (m j)) = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero (hc.i2 ⟨Zᶜ.card, by omega⟩ ρ m) (funext fun i => ?_)
      show ∑ j, (b (ρ 0) * α (ρ i.succ) (m j) - b (ρ i.succ) * α (ρ 0) (m j)) * z (m j) = 0
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ti]; ring
    have := ti 0
    rw [Finset.sum_eq_zero fun j _ => by rw [show z (m j) = 0 from congrFun v0 j, mul_zero]] at this
    exact (hc.b0 (ρ 0)).ne this
  · intro M R c hRM hc hs
    obtain ⟨m, hm⟩ := emb M hRM
    obtain ⟨ρ, -, hr⟩ := embR R
    have hρ : ∀ r, r ∉ Set.range ρ → c r = 0 := fun r hr' => by rw [hr] at hr'; exact hc r hr'
    have c4 : R.card ≤ Fintype.card (Fin 3 ⊕ μ) := Finset.card_le_univ R
    have v0 : (fun i => c (ρ i)) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero (h1.i1 ⟨R.card, by omega⟩ ρ m) (funext fun j => ?_)
      show ∑ i, c (ρ i) * α (ρ i) (m j) = 0
      rw [← hs (m j) (hm j)]
      exact Fintype.sum_of_injective ρ ρ.injective _ _ (fun r hr => by rw [hρ r hr, zero_mul]) fun _ => rfl
    intro r
    by_cases k : r ∈ Set.range ρ
    · obtain ⟨i, rfl⟩ := k; exact congrFun v0 i
    · exact hρ r k
  · intro r
    set S := ∑ s, α r s * wt μ D r s with hS
    have q0 : 0 < S := Finset.sum_pos (fun s _ => mul_pos (by linarith [h1.lo r s]) (wt_pos r s)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have e : ∀ r', ∑ s, α r' s * (wt μ D r s / S) = (∑ s, α r' s * wt μ D r s) / S := fun r' => by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by rw [mul_div_assoc]
    exact ⟨fun s => wt μ D r s / S, fun s => div_pos (wt_pos r s) q0, by rw [e, ← hS, div_self q0.ne'], fun r' hr => by rw [e, one_lt_div q0]; exact h1.fa r r' hr⟩

variable (μ) in
/-- AN OPEN SET OF TABLES for each D >= 2 and each number of rows, with one tolerance -/
theorem tab_open (hD : 2 ≤ D) : ∃ (δ : ℝ) (W : Set (Fin 3 ⊕ μ → Fin D → ℝ)), IsOpen W ∧ W.Nonempty ∧ ∀ α ∈ W, TabR δ α := by
  obtain ⟨α1, h1⟩ := cn_ex (μ := μ) hD
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (cn_open h1)
  refine ⟨min (ε / 2) (1 / 1000), Metric.ball α1 ε, Metric.isOpen_ball, ⟨α1, Metric.mem_ball_self ε0⟩, fun α ha => Cn.tab hD (fun b hb => ?_) (lt_min (by linarith) (by norm_num)) (min_le_right _ _)⟩
  refine hε (a := (α, b)) ?_
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨ha, (dist_pi_lt_iff ε0).2 fun r => ?_⟩
  rw [Real.dist_eq]; have := hb r; have := min_le_left (ε / 2) (1 / 1000); simp only [Pi.one_apply]; linarith

end PT4.Fdm

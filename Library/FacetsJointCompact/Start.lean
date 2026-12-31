/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.StartChartOver
public import Library.FacetsJointCompact.StartBodies
public import Library.FacetsJointCompact.GrowStep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Start` FROM `TriStep` AND `GrowOf`.
(1) The chart gives phi, a, c and the lists D_j. (2) The homotopy H goes from K_j to A_j(y). P(t, y) = H(|2t - 1|, y0) for t <= 1/2 and H(|2t - 1|, y) for t >= 1/2; both are K_j at t = 1/2. (3) The frame of the box is 2 times the frame of the corner, so `slab_frame` with a constant matrix applies.
(4) S is compact: phi_i <= 1 - delta on D_j for i ≠ j, |phi_i(c_j)| <= M. A point k = c + (1+e)(d - c), d in conv D_j, has phi_i(k) <= (1+e)(1-delta) + e M < 1 for e = delta/(1+M). So the bodies of `TriStep` with this e are in position. (5) `GrowOf` and `growStep` give an extension of the lists D_j from one of the lists of `TriStep`; `chart_back` goes to R^5.

Notes on the statements. `Start`, `TriStep`, `GrowOf` with no change; the last two are hypotheses. No cited theorem.

=== STATEMENTS
* box_fam : The images of a cube under an invertible matrix are a family.
* box_slab : a family D with a corner whose centre and frame are the columns of A is joined by a slab to the box of A.
* dpath : The path that goes from the value at y0 back to the constant value and then to the value at y. `start_of : TriStep -> GrowOf -> Start`.
-/

/-! # Facets joint compact: start

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

/-! ## 1. The box -/
theorem pT_one : pT true = 1 := by
  unfold pT; rw [← diagonal_one]; congr 1; funext i; fin_cases i <;> simp [sn]

theorem bx_mul (A : M4) (s : Fin 3 → Bool) : bx A s = A *ᵥ bx (pT true) s := by rw [pT_one]; unfold bx; rw [one_mulVec]

theorem bx_col (A : M4) (s : Fin 3 → Bool) : bx A s = (fun i => A i 0) + ∑ k : Fin 3, s1 (s k) • fun i => A i k.succ := by
  funext i; unfold bx
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_succ, s1]
  simp

section S

variable {S : Type} [TopologicalSpace S]

theorem box_fam {A : S → M4} (Ar : ∀ i j, Continuous fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) :
    ∃ m : S → Fin 3 × Bool → EV 4, Fam (Cn S) (fun y => bx (A y)) m fun f s => s f.1 ≠ f.2 := by
  have dt : ∀ y (p q : EV 4), (p ᵥ* (A y)⁻¹) ⬝ᵥ (A y *ᵥ q) = p ⬝ᵥ q := fun y p q => by
    rw [← Matrix.dotProduct_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (A0 y)), one_mulVec]
  refine ⟨fun y f => bf true f ᵥ* (A y)⁻¹, fun y => ?_, fun y f s => ?_, fun s i => ?_, fun f i => ?_⟩
  · let E : EV 4 ≃ₗ[ℝ] EV 4 :=
      { toFun := fun z => A y *ᵥ z, invFun := fun z => (A y)⁻¹ *ᵥ z, map_add' := fun a b => Matrix.mulVec_add _ _ _, map_smul' := fun c a => Matrix.mulVec_smul _ _ _
        left_inv := fun z => by simp only [Matrix.mulVec_mulVec]; rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (A0 y)), Matrix.one_mulVec]
        right_inv := fun z => by simp only [Matrix.mulVec_mulVec]; rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (A0 y)), Matrix.one_mulVec] }
    have := pol_lin (bx_pol true) E (fun z => z ᵥ* (A y)⁻¹) fun p q => dt y p q
    convert this using 2 with s; exact bx_mul _ _
  · rw [bx_mul, dt, bx_dot]; split_ifs with h
    · simp [h]
    · simp [h]
  · show Continuous fun y => (fun j => A y i j) ⬝ᵥ _
    exact cls_dot (PT4.Jl.cont_cls _) (fun j => Ar i j) fun j => continuous_const
  · show (fun y => bf true f ⬝ᵥ fun j => (A y)⁻¹ j i) ∈ Cn S
    refine cls_dot (PT4.Jl.cont_cls _) (fun j => continuous_const) fun j => ?_
    have : (fun y => (A y)⁻¹ j i) = fun y => (A y).det⁻¹ * (A y).adjugate j i := by funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]; exact (PT4.Jl.cont_cls _).mul _ ((PT4.Jl.cont_cls _).inv _ (cls_det (PT4.Jl.cont_cls _) Ar) A0) _ (cls_adj (PT4.Jl.cont_cls _) Ar _ _)

theorem box_cor : Cor (fun (f : Fin 3 × Bool) (s : Fin 3 → Bool) => s f.1 ≠ f.2) (fun _ => false) (fun k => k = 0) (fun k => k = 1) (fun k => k = 2) (2, true) (1, true) := by
  constructor <;> (try unfold Ed Rdg) <;> decide

theorem nrm_one {h v : EV 4} (e : h ⬝ᵥ v = 1) : nrm h v = v := by unfold nrm; rw [e, inv_one, one_smul]

/-- the slab to the box -/
theorem box_slab {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {m : S → Φ → EV 4} {Z : Φ → V → Prop} (F : Fam (Cn S) x m Z) {h : S → EV 4} (hh : CV (Cn S) h) (h1 : ∀ y v, h y ⬝ᵥ x y v = 1)
    {a b c d : V} {B B' : Φ} (C : Cor Z a b c d B B') {A : S → M4} (Ar : ∀ i j, Continuous fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (c0 : ∀ y, h y ⬝ᵥ (fun i => A y i 0) = 1)
    (e1 : ∀ y, x y b - x y a = fun i => A y i 1) (e2 : ∀ y, x y c - x y a = fun i => A y i 2) (e3 : ∀ y, x y d - x y a = fun i => A y i 3) : Slab (Cn S) h x fun y => bx (A y) := by
  obtain ⟨m', F'⟩ := box_fam Ar A0
  have ck : ∀ y (k : Fin 3), h y ⬝ᵥ (fun i => A y i k.succ) = 0 := fun y k => by
    fin_cases k
    · show h y ⬝ᵥ (fun i => A y i 1) = 0; rw [← e1, dotProduct_sub, h1, h1, sub_self]
    · show h y ⬝ᵥ (fun i => A y i 2) = 0; rw [← e2, dotProduct_sub, h1, h1, sub_self]
    · show h y ⬝ᵥ (fun i => A y i 3) = 0; rw [← e3, dotProduct_sub, h1, h1, sub_self]
  have hb : ∀ y s, h y ⬝ᵥ bx (A y) s = 1 := fun y s => by
    rw [bx_col, dotProduct_add, dotProduct_sum, c0]; simp only [dotProduct_smul, ck, smul_zero, Finset.sum_const_zero, add_zero]
  have hM : EProd (Cn S) fun _ : S => (diagonal fun _ => (2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    have := (EProd.one (F := Cn S)).dia (fun _ _ => 2) (fun _ => continuous_const) fun _ _ => two_pos
    simpa using this
  refine slab_frame (PT4.Jl.cont_cls _) hh F (fun y v => by rw [h1]; exact one_pos) F' (fun y s => by rw [hb]; exact one_pos) C box_cor hM ?_
  funext y k
  rw [bm_di]
  simp only [cfr, nrm_one (h1 y _), nrm_one (hb y _)]
  rw [e1, e2, e3]
  fin_cases k <;> (funext i; simp [bx_col, Fin.sum_univ_three, s1]; ring)

/-! ## 2. The path -/
theorem dpath {f : I × S → ℝ} (hf : Continuous f) {κ : ℝ} (h0 : ∀ y, f (0, y) = κ) (y0 : S) :
    Continuous fun x : I × S => f (Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1|, if (x.1 : ℝ) ≤ 1 / 2 then y0 else x.2) := by
  have pc : Continuous fun x : I × S => Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1| := continuous_projIcc.comp (by fun_prop)
  have : (fun x : I × S => f (Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1|, if (x.1 : ℝ) ≤ 1 / 2 then y0 else x.2)) =
      fun x : I × S => if (x.1 : ℝ) ≤ 1 / 2 then f (Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1|, y0) else f (Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1|, x.2) := by
    funext x; split_ifs <;> rfl
  rw [this]
  refine Continuous.if_le (hf.comp (pc.prodMk continuous_const)) (hf.comp (pc.prodMk continuous_snd)) (by fun_prop) continuous_const fun x hx => ?_
  have : Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1| = 0 := by rw [hx]; norm_num
  rw [this, h0, h0]

/-! ## 3. Constants for a compact S -/
theorem lbd [CompactSpace S] {ι : Type} [Finite ι] {f : ι → S → ℝ} (hf : ∀ i, Continuous (f i)) (f0 : ∀ i y, 0 < f i y) : ∃ δ : ℝ, 0 < δ ∧ ∀ i y, δ ≤ f i y := by
  classical
  have := Fintype.ofFinite ι
  have ex : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ y, δ ≤ f i y := fun i => by
    rcases isEmpty_or_nonempty S with q | q
    · exact ⟨1, one_pos, fun y => q.elim y⟩
    · obtain ⟨y, -, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hf i).continuousOn
      exact ⟨f i y, f0 i y, fun z => h (Set.mem_univ z)⟩
  choose δ h1 h2 using ex
  rcases isEmpty_or_nonempty ι with q | q
  · exact ⟨1, one_pos, fun i => q.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min δ
    exact ⟨δ i, h1 i, fun j y => (hi j).trans (h2 j y)⟩

theorem ubd [CompactSpace S] {ι : Type} [Finite ι] {f : ι → S → ℝ} (hf : ∀ i, Continuous (f i)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i y, |f i y| ≤ M := by
  have h0 : ∀ i y, 0 < (1 + |f i y|)⁻¹ := fun i y => by positivity
  obtain ⟨δ, d0, h⟩ := lbd (f := fun i y => (1 + |f i y|)⁻¹) (fun i => (continuous_const.add (hf i).abs).inv₀ fun y => by show (1 : ℝ) + |f i y| ≠ 0; positivity) h0
  refine ⟨δ⁻¹, by positivity, fun i y => ?_⟩
  have := (le_inv_comm₀ d0 (by positivity)).1 (h i y); linarith [abs_nonneg (f i y)]

/-! ## 4. Start -/
theorem start_of (hT : TriStep) (hG : GrowOf) : Start := by
  intro S _ _ _ _ J _ j0 V _ L g J2 gc fac N
  obtain ⟨l, a, b, c, d, B, B', A, lc, P, C, Ae, K, H, Hc, Hd, -, Hr, H0, H1⟩ := N
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  have nV : ∀ j, Nonempty (V j) := fun j => ⟨a j⟩
  let _ : ∀ j, Fintype (Ft (L j)) := fun j => Fintype.ofFinite _
  have hB : ∀ y, (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0)).det ≠ 0 := fun y => Bm_det (sg_pM (P y) J2) (sg_mM (P y) J2 j0) (mM_li (P y) J2 (fac y) j0 (C j0))
  let D : S → ∀ j, V j → EV 4 := fun y j v => Dq (fun j => l j y) (g y) a b c d j0 j v
  let φ : J → S → EV 4 := fun j y => fq (fun j => l j y) (g y) a b c d j0 j
  let α : J → S → ℝ := fun j y => aq (fun j => l j y) (g y) j
  let ce : J → S → EV 4 := fun j y => cq (fun j => l j y) (g y) a b c d j0 j
  have φc : ∀ j, CV (Cn S) (φ j) := cs_f J2 P lc gc
  have αc : ∀ j, Continuous (α j) := cs_a J2 P lc gc
  have cc : ∀ j, CV (Cn S) (ce j) := cs_c J2 P lc gc hB
  have Dc : ∀ j v, CV (Cn S) fun y => D y j v := cs_D J2 P lc gc hB
  choose m Fm using fun j => chart_fam J2 P lc gc hB fac j
  have D1 : ∀ y j v, φ j y ⬝ᵥ D y j v = 1 := fun y => q_one (P y) J2 (hB y)
  have Dl : ∀ y i j, i ≠ j → ∀ v, φ i y ⬝ᵥ D y j v < 1 := fun y => q_lt (P y) J2 (hB y)
  have oc : ∀ y j, φ j y ⬝ᵥ ce j y = 1 := fun y => q_oc (P y) J2 (hB y)
  have mn : ∀ y j, ce j y = (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, D y j v := fun y j => cq_mean j
  have cl : ∀ y j, _ := fun y j => col (hB y) (Ae y j)
  have Ac : ∀ j i k, Continuous fun y => A j y i k := fun j i k => by
    have := (Hc j i k : Continuous _).comp (Continuous.prodMk (continuous_const (y := (1 : I))) (continuous_id (X := S)))
    refine this.congr fun y => ?_; show H j (1, y) i k = _; rw [H1]
  have A0 : ∀ j y, (A j y).det ≠ 0 := fun j y => H1 j y ▸ Hd j (1, y)
  -- the constants
  obtain ⟨δ, d0, hδ⟩ := lbd (S := S) (ι := {q : J × (Σ j, V j) // q.1 ≠ q.2.1}) (f := fun q y => 1 - φ q.1.1 y ⬝ᵥ D y q.1.2.1 q.1.2.2) (fun q => continuous_const.sub (CV.dot (PT4.Jl.cont_cls _) (φc _) (Dc _ _))) fun q y => sub_pos.2 (Dl y _ _ q.2 _)
  obtain ⟨M, M0, hM⟩ := ubd (S := S) (ι := J × J) (f := fun q y => φ q.1 y ⬝ᵥ ce q.2 y) fun q => CV.dot (PT4.Jl.cont_cls _) (φc _) (cc _)
  have e0 : 0 < δ / (1 + M) := by positivity
  have mi : ∀ y j f, 0 < m j y f ⬝ᵥ ce j y := fun y j f => by
    rw [mn, dotProduct_smul, dotProduct_sum]
    refine mul_pos (by have := Fintype.card_pos (α := V j); positivity) ?_
    obtain ⟨v, hv⟩ := ((Fm j).pol y).nz f
    exact Finset.sum_pos' (fun v _ => ((Fm j).pol y).nn f v) ⟨v, Finset.mem_univ _, hv⟩
  choose U Φ iU iΦ k mk Zk Fk tr k1 kin ks kp using fun j => hT S (V j) (Ft (L j)) (fun y v => D y j v) (m j) _ (φ j) (ce j) (Fm j) (φc j) (cc j) (fun y v => D1 y j v) (fun y => oc y j) (fun y f => mi y j f) _ e0
  let PP : J → I × S → M4 := fun j x => H j (Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1|, if (x.1 : ℝ) ≤ 1 / 2 then y0 else x.2)
  have P1 : ∀ j y, PP j (1, y) = A j y := fun j y => by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one |2 * ((1 : I) : ℝ) - 1| = 1 := by norm_num
    show H j (_, if ((1 : I) : ℝ) ≤ 1 / 2 then y0 else y) = _
    rw [h1, if_neg (by norm_num), H1]
  have P0 : ∀ j y, PP j (0, y) = A j y0 := fun j y => by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one |2 * ((0 : I) : ℝ) - 1| = 1 := by norm_num
    show H j (_, if ((0 : I) : ℝ) ≤ 1 / 2 then y0 else y) = _
    rw [h1, if_pos (by norm_num), H1]
  refine ⟨U, Φ, iU, iΦ, fun y j u => k j y u, fun y j f => mk j y f, Zk, φ, α, ce, PP, y0, l, ?_, ?_, fun X => ?_⟩
  · refine ⟨Fk, tr, φc, αc, cc, fun y j u => k1 j y u, fun y i j ij u => ?_, fun y j => a_pos (P y) J2 j, fun y => q_az (P y) J2, fun y => q_a1 (P y) J2, oc, fun y j f => kin j y f, fun y => q_bal J2 (hB y)⟩
    obtain ⟨β, b0, b1, e⟩ := kp j y u
    show φ i y ⬝ᵥ k j y u < 1
    rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_sum, smul_eq_mul]
    have t : ∑ v, φ i y ⬝ᵥ (β v • D y j v) ≤ 1 - δ := by
      calc ∑ v, φ i y ⬝ᵥ (β v • D y j v) ≤ ∑ v, β v * (1 - δ) := Finset.sum_le_sum fun v _ => by
            rw [dotProduct_smul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [hδ ⟨(i, ⟨j, v⟩), ij⟩ y]) (b0 v)
        _ = 1 - δ := by rw [← Finset.sum_mul, b1, one_mul]
    have u1 := (abs_le.1 (hM (i, j) y)).1
    have en : δ / (1 + M) * (1 + M) = δ := div_mul_cancel₀ _ (by positivity)
    set ε := δ / (1 + M)
    have q1 := mul_le_mul_of_nonneg_left t (show 0 ≤ 1 + ε by linarith)
    have q2 := mul_le_mul_of_nonneg_left u1 e0.le
    have q3 := mul_pos e0 d0
    simp only at q2
    nlinarith
  · refine ⟨fun j i n => dpath (κ := K j i n) (Hc j i n) (fun y => by rw [H0]) y0, fun j x => Hd j _, fun x i j ij t t0 => Hr _ i j ij t t0, fun j y => by rw [P0, P1], fun j y i => ?_, fun j y n => ?_, fun j => ?_⟩
    · rw [P1]; exact (congrFun (cl y j).1 i).symm
    · simp only [P1]
      fin_cases n
      · show φ j y ⬝ᵥ (fun i => A j y i 1) = 0; rw [← (cl y j).2.1, dotProduct_sub]; exact sub_eq_zero.2 ((D1 y j _).trans (D1 y j _).symm)
      · show φ j y ⬝ᵥ (fun i => A j y i 2) = 0; rw [← (cl y j).2.2.1, dotProduct_sub]; exact sub_eq_zero.2 ((D1 y j _).trans (D1 y j _).symm)
      · show φ j y ⬝ᵥ (fun i => A j y i 3) = 0; rw [← (cl y j).2.2.2, dotProduct_sub]; exact sub_eq_zero.2 ((D1 y j _).trans (D1 y j _).symm)
    · simp only [P1]
      obtain ⟨W, Ψ, i1, i2, x, q, Z, e, e', f0, f1, Q, -⟩ := ks j
      refine Slab.trans (PT4.Jl.cont_cls _) (by norm_num) (φc j) (Slab.symm (PT4.Jl.cont_cls _) (φc j) ⟨W, Ψ, i1, i2, x, q, Z, e, e', f0, f1, Q⟩) ?_
      exact box_slab (Fm j) (φc j) (fun y v => D1 y j v) (C j) (Ac j) (A0 j) (fun y => (cl y j).1 ▸ oc y j) (fun y => (cl y j).2.1) (fun y => (cl y j).2.2.1) fun y => (cl y j).2.2.2
  · refine chart_back J2 P lc gc hB (growStep S (Cn S) (PT4.Jl.cont_cls _) J J2 V U (lf φ α) (fun y j v => up 1 (D y j v)) (fun y j u => up 1 (k j y u)) X fun j => ?_)
    have sg : (fun y => sgm fun i => lf φ α i y) = fun _ => up 1 0 := by
      funext y
      have h1 : ∑ i, α i y = 1 := q_a1 (P y) J2
      have h2 : ∑ i, α i y • φ i y = 0 := q_az (P y) J2
      unfold sgm lf; simp only [up_smul]
      funext n; refine Fin.cases ?_ (fun n => ?_) n
      · rw [Finset.sum_apply]; show ∑ i, α i y * 1 = 1; simpa using h1
      · rw [Finset.sum_apply]; show ∑ i, (α i y • -φ i y) n = 0
        have := congrFun h2 n; rw [Finset.sum_apply] at this
        simpa [Finset.sum_neg_distrib] using this
    rw [sg]
    exact hG S (V j) (U j) (φ j) (α j) (fun y v => D y j v) (fun y u => k j y u) (φc j) (αc j) (fun y => a_pos (P y) J2 j) (fun y v => D1 y j v) (fun y u => k1 j y u) (ks j)

end S

end PT4.Jq

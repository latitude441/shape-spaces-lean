/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Win
public import Library.FacetEveryDimension.Thin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE STRICT CONDITIONS ARE OPEN, and the window list in the words of the abstract thin family.
(1) `InnP W φ` says that the point ((φ x/φ 1, φ X/φ 1), (φ z/φ 1, φ Z/φ 1); φ s_j/φ 1) lies in an open set (`inn_iff`). So each condition of `OC` is a strict inequality between functions that are continuous at the given point; finitely many of them hold near it (`oc_open`).
(2) The heights, the pins and the core are continuous functions; the pins have the value 1 at the constant function; the height of g is the number Z with pin(Z) g = 0 (`absE`). (3) The table of the pins holds as long as the finitely many strict conditions on the vectors hold.

Notes on the statements. No cited theorem.

=== STATEMENTS
* oc_open : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The strict conditions `OC` are open in the vertices, the facet forms and the further vectors (`oc_open`), and the window list is the list of the abstract window (`absE`).
-/

/-! # Facet every dimension: open

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix one)

section

variable {r : ℕ}

/-- the i-th coordinate function -/
def cE (r : ℕ) (i : Fin 5) : FF r := (Pi.single i 1, 0)

theorem one_E : ((one, 0) : FF r) = cE r 0 := by
  unfold cE; congr 1; ext i; fin_cases i <;> simp [PT4.Dim.one]

theorem dual_all (φ : Dual ℝ (FF r)) (w : FF r) : φ w = ∑ i, w.1 i * φ (cE r i) + ∑ j, w.2 j * φ (PT4.Dim.pp j) := by
  have e1 : w.1 = ∑ i, w.1 i • (Pi.single i 1 : F5) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  have e2 : φ (w.1, 0) = ∑ i, w.1 i * φ (cE r i) := by
    have : ((w.1, 0) : FF r) = ∑ i, w.1 i • cE r i := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; exact e1
      · rw [Prod.snd_sum]; simp [cE]
    rw [this, map_sum]; simp only [map_smul, smul_eq_mul]
  rw [show φ w = _ from PT4.Dim.K.dual_split φ w.1 w.2, e2]; rfl

theorem pnt_all (p q : ℝ × ℝ) (τ : Fin r → ℝ) (w : FF r) : pnt p q τ w = w.1 0 + p.1 * w.1 1 + p.2 * w.1 2 + q.1 * w.1 3 + q.2 * w.1 4 + ∑ j, τ j * w.2 j := pnt_apply p q τ w

theorem inn_iff {W : ℝ} {φ : Dual ℝ (FF r)} : InnP W φ ↔ 0 < φ (cE r 0) ∧ (φ (cE r 1) / φ (cE r 0)) ^ 2 + 1 < φ (cE r 2) / φ (cE r 0) ∧ (φ (cE r 3) / φ (cE r 0)) ^ 2 + 1 < φ (cE r 4) / φ (cE r 0) ∧
    φ (cE r 2) / φ (cE r 0) < W ^ 2 ∧ φ (cE r 4) / φ (cE r 0) < W ^ 2 ∧ ∀ j, 0 < φ (PT4.Dim.pp j) / φ (cE r 0) ∧ φ (PT4.Dim.pp j) / φ (cE r 0) < 1 := by
  unfold InnP; rw [one_E]
  constructor
  · rintro ⟨h0, p, q, τ, e, h1, h2, h3, h4, h5⟩
    have v : ∀ w, φ w / φ (cE r 0) = pnt p q τ w := fun w => by
      have := LinearMap.congr_fun e w
      rw [LinearMap.smul_apply, smul_eq_mul] at this
      rw [div_eq_iff h0.ne', mul_comm]; exact this
    have e1 : pnt p q τ (cE r 1) = p.1 := by rw [pnt_all]; simp [cE]
    have e2 : pnt p q τ (cE r 2) = p.2 := by rw [pnt_all]; simp [cE]
    have e3 : pnt p q τ (cE r 3) = q.1 := by rw [pnt_all]; simp [cE]
    have e4 : pnt p q τ (cE r 4) = q.2 := by rw [pnt_all]; simp [cE]
    have e5 : ∀ j, pnt p q τ (PT4.Dim.pp j) = τ j := fun j => pnt_e p q τ j
    simp only [v, e1, e2, e3, e4, e5]
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨h0, (φ (cE r 1) / φ (cE r 0), φ (cE r 2) / φ (cE r 0)), (φ (cE r 3) / φ (cE r 0), φ (cE r 4) / φ (cE r 0)), fun j => φ (PT4.Dim.pp j) / φ (cE r 0), LinearMap.ext fun w => ?_, h1, h2, h3, h4, h5⟩
    rw [LinearMap.smul_apply, pnt_all, dual_all φ w, Fin.sum_univ_five, smul_eq_mul, mul_add, Finset.mul_sum]
    have n0 := h0.ne'
    congr 1
    · show _ = φ (cE r 0) * (w.1 0 + φ (cE r 1) / φ (cE r 0) * w.1 1 + φ (cE r 2) / φ (cE r 0) * w.1 2 + φ (cE r 3) / φ (cE r 0) * w.1 3 + φ (cE r 4) / φ (cE r 0) * w.1 4)
      field_simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      show _ = φ (cE r 0) * (φ (PT4.Dim.pp j) / φ (cE r 0) * w.2 j)
      field_simp

variable {X : Type} [TopologicalSpace X] {x0 : X}

theorem inn_open {W : ℝ} {φ : X → Dual ℝ (FF r)} (c : ∀ w, ContinuousAt (fun x => φ x w) x0) (h : InnP W (φ x0)) : ∀ᶠ x in 𝓝 x0, InnP W (φ x) := by
  simp only [inn_iff] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have q := fun w => (c w).div (c (cE r 0)) h0.ne'
  refine ((c _).eventually (lt_mem_nhds h0)).and ((((q _).pow 2).add continuousAt_const).eventually_lt (q _) h1 |>.and ((((q _).pow 2).add continuousAt_const).eventually_lt (q _) h2 |>.and
    (((q _).eventually (gt_mem_nhds h3)).and (((q _).eventually (gt_mem_nhds h4)).and (eventually_all.2 fun j => ((q _).eventually (lt_mem_nhds (h5 j).1)).and ((q _).eventually (gt_mem_nhds (h5 j).2)))))))

theorem bd_open {W : ℝ} {w : X → FF r} (c : ContinuousAt w x0) (h : Bd W (w x0)) : ∀ᶠ x in 𝓝 x0, Bd W (w x) := by
  have c1 : ∀ i, ContinuousAt (fun x => (w x).1 i) x0 := fun i => (continuousAt_pi.1 (continuousAt_fst.comp c)) i
  have c2 : ∀ j, ContinuousAt (fun x => (w x).2 j) x0 := fun j => (continuousAt_pi.1 (continuousAt_snd.comp c)) j
  have cs : ContinuousAt (fun x => |(w x).1 0| + |(w x).1 1| + |(w x).1 3| + ∑ j, |(w x).2 j|) x0 := by
    refine (((c1 0).abs.add (c1 1).abs).add (c1 3).abs).add ?_
    have cc : Continuous fun v : Fin r → ℝ => ∑ j, |v j| := by fun_prop
    exact cc.continuousAt.comp (continuousAt_snd.comp c)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ((c1 2).eventually (lt_mem_nhds h1)).and (((c1 4).eventually (lt_mem_nhds h2)).and ((cs.eventually_lt (continuousAt_const.mul (c1 2)) h3).and (cs.eventually_lt (continuousAt_const.mul (c1 4)) h4)))

theorem sm_c (θ : FF r ≃ₗ[ℝ] EV (r + 5)) : Continuous θ.symm := LinearMap.continuous_of_finiteDimensional θ.symm.toLinearMap

theorem th_c (θ : FF r ≃ₗ[ℝ] EV (r + 5)) : Continuous θ := LinearMap.continuous_of_finiteDimensional θ.toLinearMap

theorem pin_Z {J : Type} (d : Pd r J) (j : J) (Z : ℝ) (w : FF r) : d.pin j Z w = d.pin j 0 w + Z * w.1 4 := by
  unfold Pd.pin; rw [pnt_all, pnt_all]; ring

theorem pin_c {J : Type} (d : Pd r J) (j : J) : Continuous fun x : ℝ × FF r => d.pin j x.1 x.2 := by
  have : (fun x : ℝ × FF r => d.pin j x.1 x.2) = fun x => d.pin j 0 x.2 + x.1 * x.2.1 4 := funext fun x => pin_Z d j x.1 x.2
  rw [this]
  have c0 : Continuous (d.pin j 0) := LinearMap.continuous_of_finiteDimensional _
  fun_prop

theorem hgt_at {J : Type} (d : Pd r J) (j : J) {w : X → FF r} (c : ContinuousAt w x0) (h : (w x0).1 4 ≠ 0) : ContinuousAt (fun x => d.hgt j (w x)) x0 := by
  have c0 : Continuous (d.pin j 0) := LinearMap.continuous_of_finiteDimensional _
  exact (c0.continuousAt.comp c).neg.div ((continuousAt_pi.1 (continuousAt_fst.comp c)) 4) h

theorem hgt_iff {J : Type} (d : Pd r J) (j : J) {w : FF r} (h : 0 < w.1 4) (Z : ℝ) : d.hgt j w = Z ↔ d.pin j Z w = 0 := by
  rw [pin_Z, Pd.hgt, div_eq_iff h.ne']
  constructor <;> intro e <;> linarith

variable {I V J : Type} [Finite I] [Finite V] [Finite J] {θ : FF r ≃ₗ[ℝ] EV (r + 5)} {h0 : EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I}

theorem InnP.o {W : ℝ} {P : EV (r + 5)} (h : InnP W (pf θ P)) : 0 < P ⬝ᵥ θ (one, 0) := h.1

theorem cf_at {y : X → V → EV (r + 5)} {P G : X → I → EV (r + 5)} (hy : ContinuousAt y x0) (hP : ContinuousAt P x0) (hG : ContinuousAt G x0) (p0 : ∀ e, P x0 e ⬝ᵥ θ (one, 0) ≠ 0) (c : V ⊕ I) :
    ContinuousAt (fun x => cfg θ (y x) (P x) (G x) c) x0 := by
  rcases c with f | e
  · exact (continuousAt_pi.1 hy) f
  · exact gA_at ((continuousAt_pi.1 hP) e) ((continuousAt_pi.1 hG) e) (p0 e)

/-- THE STRICT CONDITIONS ARE OPEN -/
theorem oc_open {W Δ : ℝ} {y : X → V → EV (r + 5)} {P G : X → I → EV (r + 5)} (hy : ContinuousAt y x0) (hP : ContinuousAt P x0) (hG : ContinuousAt G x0) (h00 : h0 ⬝ᵥ θ (one, 0) ≠ 0)
    (h : OC θ h0 d q W Δ (y x0) (P x0) (G x0)) : ∀ᶠ x in 𝓝 x0, OC θ h0 d q W Δ (y x) (P x) (G x) := by
  have p0 := fun e => (h.inn e).1.ne'
  have cg := cf_at (θ := θ) hy hP hG p0
  have cw : ∀ c, ContinuousAt (fun x => cf θ (y x) (P x) (G x) c) x0 := fun c => (sm_c θ).continuousAt.comp (cg c)
  have cP := fun e => (continuousAt_pi.1 hP) e
  have ch : ∀ j, ContinuousAt (fun x => d.hgt j (cf θ (y x) (P x) (G x) (q j))) x0 := fun j => hgt_at d j (cw (q j)) (h.bd (q j)).2.1.ne'
  have cl : ∀ e, ContinuousAt (fun x => lift θ h0 (geo θ (P x e) (G x e))) x0 := fun e => (dot_at continuousAt_const (cg (.inr e))).div continuousAt_const h00
  have ca : ∀ e e', ContinuousAt (fun x => ab θ h0 (P x e) (geo θ (P x e') (G x e'))) x0 := fun e e' => (dot_at (cP e) (cg (.inr e'))).sub ((cl e').mul (dot_at (cP e) continuousAt_const))
  have imp : ∀ {p : Prop} {R : X → Prop}, (p → ∀ᶠ x in 𝓝 x0, R x) → ∀ᶠ x in 𝓝 x0, p → R x := fun {p R} H => by
    by_cases k : p
    · exact (H k).mono fun x a _ => a
    · exact Eventually.of_forall fun x a => absurd a k
  have e1 : ∀ᶠ x in 𝓝 x0, ∀ c, Bd W (cf θ (y x) (P x) (G x) c) := eventually_all.2 fun c => bd_open (cw c) (h.bd c)
  have e2 : ∀ᶠ x in 𝓝 x0, ∀ j, 0 < dg d q (cf θ (y x) (P x) (G x)) j ∧ dg d q (cf θ (y x) (P x) (G x)) j < Δ := eventually_all.2 fun j =>
    (((ch j).sub continuousAt_const).eventually (lt_mem_nhds (h.ht j).1)).and (((ch j).sub continuousAt_const).eventually (gt_mem_nhds (h.ht j).2))
  have e3 : ∀ᶠ x in 𝓝 x0, ∀ j c, c ≠ q j → 0 < d.pin j (d.hgt j (cf θ (y x) (P x) (G x) (q j))) (cf θ (y x) (P x) (G x) c) := eventually_all.2 fun j => eventually_all.2 fun c => imp fun k =>
    ((pin_c d j).continuousAt.comp ((ch j).prodMk (cw c))).eventually (lt_mem_nhds (h.pin j c k))
  have e4 : ∀ᶠ x in 𝓝 x0, ∀ e, InnP W (pf θ (P x e)) := eventually_all.2 fun e => inn_open (φ := fun x => pf θ (P x e)) (fun w => dot_at (cP e) continuousAt_const) (h.inn e)
  have e5 : ∀ᶠ x in 𝓝 x0, ∀ e, 0 < lift θ h0 (geo θ (P x e) (G x e)) := eventually_all.2 fun e => (cl e).eventually (lt_mem_nhds (h.up e))
  have e6 : ∀ᶠ x in 𝓝 x0, ∀ e e', e' ≠ e → 0 < ab θ h0 (P x e) (geo θ (P x e') (G x e')) := eventually_all.2 fun e => eventually_all.2 fun e' => imp fun k => (ca e e').eventually (lt_mem_nhds (h.s2 e e' k))
  have e7 : ∀ᶠ x in 𝓝 x0, ∀ e e', e' ≠ e → ab θ h0 (P x e) (geo θ (P x e) (G x e)) * ab θ h0 (P x e') (geo θ (P x e') (G x e')) < ab θ h0 (P x e) (geo θ (P x e') (G x e')) * ab θ h0 (P x e') (geo θ (P x e) (G x e)) :=
    eventually_all.2 fun e => eventually_all.2 fun e' => imp fun k => ((ca e e).mul (ca e' e')).eventually_lt ((ca e e').mul (ca e' e)) (h.s3 e e' k)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7] with x a1 a2 a3 a4 a5 a6 a7
  exact ⟨a1, a2, a3, a4, a5, a6, a7⟩

end

section

variable {r nb : ℕ} {I V J : Type}

/-- the names of the core -/
abbrev Kc (r : ℕ) (I V J : Type) {nb : ℕ} (A : Dat r J nb) : Type := {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ (V ⊕ I)) // ¬ IsG k}

noncomputable def pnE (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (d : Pd r J) (j : J) (Z : ℝ) : EV (r + 5) := dv ((d.pin j Z).comp θ.symm.toLinearMap)

noncomputable def htE (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (d : Pd r J) (j : J) (g : EV (r + 5)) : ℝ := d.hgt j (θ.symm g)

noncomputable def bE (θ : FF r ≃ₗ[ℝ] EV (r + 5)) : EV (r + 5) := dv (((LinearMap.proj (4 : Fin 5) : F5 →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ F5 (Fin r → ℝ))).comp θ.symm.toLinearMap)

/-- the names of the whole list -/
def em (A : Dat r J nb) : Kc r I V J A ⊕ (V ⊕ I) → Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ (V ⊕ I)) := Sum.elim (fun k => k.1) fun c => .l (.inr c)

theorem em_sur (A : Dat r J nb) (i : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ (V ⊕ I))) : ∃ x, em A x = i := by
  rcases i with t | t | c | l | l | k | c
  · exact ⟨.inl ⟨.v t, fun h => h⟩, rfl⟩
  · exact ⟨.inl ⟨.u t, fun h => h⟩, rfl⟩
  · exact c.elim
  · exact ⟨.inl ⟨.p l, fun h => h⟩, rfl⟩
  · exact ⟨.inl ⟨.q l, fun h => h⟩, rfl⟩
  · exact ⟨.inl ⟨.l (.inl k), fun h => h⟩, rfl⟩
  · exact ⟨.inr c, rfl⟩

variable {θ : FF r ≃ₗ[ℝ] EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I} {A : Dat r J nb} {W Δ B : ℕ}

theorem pnE_dot (j : J) (Z : ℝ) (g : EV (r + 5)) : pnE θ d j Z ⬝ᵥ g = d.pin j Z (θ.symm g) := dv_dot _ _

theorem bE_dot (g : EV (r + 5)) : bE θ ⬝ᵥ g = (θ.symm g).1 4 := dv_dot _ _

/-- the strict conditions on the vectors alone -/
structure OG (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (d : Pd r J) (q : J → V ⊕ I) (Δ : ℝ) (g : V ⊕ I → EV (r + 5)) : Prop where
  b : ∀ c, 0 < (θ.symm (g c)).1 4
  h : ∀ j, 0 < d.hgt j (θ.symm (g (q j))) - (d.v j : ℝ) ^ 2 ∧ d.hgt j (θ.symm (g (q j))) - (d.v j : ℝ) ^ 2 < Δ
  p : ∀ j c, c ≠ q j → 0 < d.pin j (d.hgt j (θ.symm (g (q j)))) (θ.symm (g c))

theorem og_open [Finite I] [Finite V] [Finite J] {g1 : V ⊕ I → EV (r + 5)} (h : OG θ d q Δ g1) : ∀ᶠ g in 𝓝 g1, OG θ d q Δ g := by
  have cw : ∀ c, ContinuousAt (fun g : V ⊕ I → EV (r + 5) => θ.symm (g c)) g1 := fun c => (sm_c θ).continuousAt.comp (continuous_apply c).continuousAt
  have ch : ∀ j, ContinuousAt (fun g : V ⊕ I → EV (r + 5) => d.hgt j (θ.symm (g (q j)))) g1 := fun j => hgt_at d j (cw (q j)) (h.b (q j)).ne'
  have e1 : ∀ᶠ g in 𝓝 g1, ∀ c, 0 < (θ.symm (g c)).1 4 := eventually_all.2 fun c => ((continuousAt_pi.1 (continuousAt_fst.comp (cw c))) 4).eventually (lt_mem_nhds (h.b c))
  have e2 : ∀ᶠ g in 𝓝 g1, ∀ j, 0 < d.hgt j (θ.symm (g (q j))) - (d.v j : ℝ) ^ 2 ∧ d.hgt j (θ.symm (g (q j))) - (d.v j : ℝ) ^ 2 < Δ := eventually_all.2 fun j =>
    (((ch j).sub continuousAt_const).eventually (lt_mem_nhds (h.h j).1)).and (((ch j).sub continuousAt_const).eventually (gt_mem_nhds (h.h j).2))
  have e3 : ∀ᶠ g in 𝓝 g1, ∀ j c, c ≠ q j → 0 < d.pin j (d.hgt j (θ.symm (g (q j)))) (θ.symm (g c)) := eventually_all.2 fun j => eventually_all.2 fun c => by
    by_cases k : c = q j
    · exact Eventually.of_forall fun g a => absurd k a
    · exact (((pin_c d j).continuousAt.comp ((ch j).prodMk (cw c))).eventually (lt_mem_nhds (h.p j c k))).mono fun g a _ => a
  filter_upwards [e1, e2, e3] with g a1 a2 a3
  exact ⟨a1, a2, a3⟩

end

end PT4.Dm.W

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The constant core of `SmallExt`.
The vectors span R^5: a form that is 0 on all of them is c l_i, and l_i > 0 on the body j, so c = 0. A vertex v of the body j is cut out by q + N l_j, q the form of v in the body, N large. So the cone is pointed with these vertices; its facets are the extreme zero sets; the set of the body j is one of them, because the forms that are 0 on it are the multiples of l_j. `pol_of` gives the double description; for the facet j we take the form l_j itself. For a box: a form (t, b) with t + b . M w_s = 0 for all signs s has b M = (-t, 0, 0, 0) = -t phi M, so it is t (1, -phi). The vertex s has the form 3 - sum s_k x_k in the coordinates of the box.

Notes on the statements. Nothing is said on the other facets. No cited theorem.

=== STATEMENTS
* ext_forms : a constant list of m >= 2 bodies in R^5 and forms l_j such that l_j is 0 on the body j and positive on the others, each form that is 0 on the body j is a multiple of l_j, and each vertex of the body j has a form that is 0 at it and positive at the others of the body: there is an extension (constant in y) with exactly the forms l_j.
* core_ext : This for the boxes M_j [-1,1]^3 on the hyperplanes phi_j = 1 of R^4 with phi_i < 1 on the box j.
* big1 : Finitely many conditions with one large factor
-/

/-! # Facets joint compact: small core

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

/-- finitely many conditions with one large factor -/
theorem big1 {ι : Type} [Finite ι] (a b : ι → ℝ) (b0 : ∀ i, 0 < b i) : ∃ N : ℝ, 0 < N ∧ ∀ i, 0 < a i + N * b i := by
  obtain ⟨N, -, h, h'⟩ := PT4.Jl.big (PT4.Jl.cont_cls Unit) (a := fun _ => a) (b := fun _ => b) (fun i => continuous_const) (fun i => continuous_const) fun _ => b0
  exact ⟨N (), h (), h' ()⟩

/-- **A CONSTANT SYSTEM HAS AN EXTENSION WITH THE GIVEN FORMS** -/
theorem ext_forms {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] {g : ∀ j, V j → EV 5} {l : J → EV 5} {q0 : EV 5}
    (h0 : ∀ j v, 0 < q0 ⬝ᵥ g j v) (P : PosM g l) (an : ∀ j (D : EV 5), (∀ v, D ⬝ᵥ g j v = 0) → ∃ c : ℝ, D = c • l j) (vt : ∀ j v, ∃ q : EV 5, q ⬝ᵥ g j v = 0 ∧ ∀ v', v' ≠ v → 0 < q ⬝ᵥ g j v') :
    ExtM (Cn S) (fun j _ => l j) fun _ => g := by
  classical
  have oth : ∀ j : J, ∃ i, i ≠ j := fun j => Fintype.exists_ne_of_one_lt_card (by omega) j
  obtain ⟨j1⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let x : (Σ j, V j) → EV 5 := fun u => g u.1 u.2
  have ln : ∀ j (u : Σ j, V j), 0 ≤ l j ⬝ᵥ x u := fun j ⟨i, v⟩ => by
    by_cases q : j = i
    · subst q; exact (P.z j v).ge
    · exact (P.p j i q v).le
  have lz : ∀ j (u : Σ j, V j), l j ⬝ᵥ x u = 0 ↔ u.1 = j := fun j ⟨i, v⟩ => by
    by_cases q : j = i
    · subst q; exact iff_of_true (P.z j v) rfl
    · exact iff_of_false (P.p j i q v).ne' fun h => q h.symm
  have dvz : ∀ (D : Dual ℝ (EV 5)), D = vd (dv D) := fun D => LinearMap.ext fun z => (dv_dot D z).symm
  have X : PU6.HPoly x := by
    refine ⟨?_, ⟨vd q0, fun ⟨i, v⟩ => h0 i v⟩, fun ⟨j, v⟩ => ?_⟩
    · by_contra q
      obtain ⟨D, D0, hD⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
      have z : ∀ u, dv D ⬝ᵥ x u = 0 := fun u => by rw [dv_dot]; exact hD (Submodule.subset_span ⟨u, rfl⟩)
      obtain ⟨i, hi⟩ := oth j1
      obtain ⟨c, hc⟩ := an i (dv D) fun v => z ⟨i, v⟩
      obtain ⟨v⟩ : Nonempty (V j1) := inferInstance
      have := z ⟨j1, v⟩
      rw [hc, smul_dotProduct, smul_eq_mul] at this
      have c0 : c = 0 := (mul_eq_zero.1 this).resolve_right (P.p i j1 hi v).ne'
      exact D0 (by rw [dvz D, hc, c0, zero_smul]; exact LinearMap.ext fun z => by rw [vd_apply, zero_dotProduct]; rfl)
    · obtain ⟨q, q1, q2⟩ := vt j v
      obtain ⟨N, N0, hN⟩ := big1 (ι := {u : Σ j, V j // u.1 ≠ j}) (fun u => q ⬝ᵥ x u.1) (fun u => l j ⬝ᵥ x u.1) fun u => lt_of_le_of_ne (ln j _) fun h => u.2 ((lz j _).1 h.symm)
      refine ⟨vd (q + N • l j), ?_, fun u ne => ?_⟩
      · rw [vd_apply, add_dotProduct, smul_dotProduct]; show q ⬝ᵥ g j v + N * (l j ⬝ᵥ g j v) = 0; rw [q1, P.z]; ring
      · rw [vd_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
        by_cases ij : u.1 = j
        · obtain ⟨i, v'⟩ := u; obtain rfl : i = j := ij
          rw [(lz i _).2 rfl, mul_zero, add_zero]; exact q2 v' fun e => ne (by rw [e])
        · exact hN ⟨u, ij⟩
  let Fc' : J → Set (Σ j, V j) := fun j => {u | vd (l j) (x u) = 0}
  have EF : ∀ j, Ext x (Fc' j) := fun j => by
    refine Ext.of_extreme X (fun h => ?_) (ln j) fun D hD => ?_
    · obtain ⟨i, hi⟩ := oth j
      obtain ⟨v⟩ : Nonempty (V i) := inferInstance
      have := P.p j i hi.symm v
      rw [← vd_apply, h] at this; exact lt_irrefl _ this
    · obtain ⟨c, hc⟩ := an j (dv D) fun v => by rw [dv_dot]; exact hD ⟨j, v⟩ (P.z j v)
      exact ⟨c, by rw [dvz D, hc]; exact LinearMap.ext fun z => by rw [vd_apply, smul_dotProduct]; rfl⟩
  have Fi : Function.Injective Fc' := fun i j h => by
    obtain ⟨v⟩ : Nonempty (V i) := inferInstance
    have : (⟨i, v⟩ : Σ j, V j) ∈ Fc' j := h ▸ P.z i v
    exact (lz j _).1 this
  let Φ := {T : Set (Σ j, V j) // Ext x T}
  let _ : Fintype Φ := Fintype.ofFinite _
  choose ψ ψ1 ψ2 using fun T : Φ => T.2.1
  let G : Φ → EV 5 := fun T => if h : ∃ j, Fc' j = T.1 then l h.choose else dv (ψ T)
  have Gj : ∀ j, G ⟨Fc' j, EF j⟩ = l j := fun j => by
    have h : ∃ i, Fc' i = Fc' j := ⟨j, rfl⟩
    show (if h : ∃ i, Fc' i = Fc' j then l h.choose else _) = _
    rw [dif_pos h, Fi h.choose_spec]
  have Gn : ∀ T u, 0 ≤ G T ⬝ᵥ x u := fun T u => by
    simp only [G]; split_ifs with h
    · exact ln _ u
    · rw [dv_dot]; exact ψ1 T u
  have Gz : ∀ T u, G T ⬝ᵥ x u = 0 ↔ u ∈ T.1 := fun T u => by
    simp only [G]; split_ifs with h
    · conv_rhs => rw [← h.choose_spec]
      exact Iff.rfl
    · rw [dv_dot]; conv_rhs => rw [ψ2 T]
      exact Iff.rfl
  have Q : Pol x G := pol_of X G (fun T => T.1) Gn Gz (fun T => T.2) Subtype.val_injective fun T hT => ⟨⟨T, hT⟩, rfl⟩
  refine ⟨Σ j, V j, Φ, inferInstance, inferInstance, fun _ => x, fun _ => G, fun T u => u ∈ T.1, fun j v => ⟨j, v⟩, fun j => ⟨Fc' j, EF j⟩, ⟨fun _ => Q, fun _ => Gz, fun _ _ => continuous_const, fun _ _ => continuous_const⟩, fun _ _ _ => rfl, fun _ j => Gj j, fun j u => ?_, fun j => sigma_mk_injective, fun i j n u h h' => ?_⟩
  · refine (lz j u).trans ⟨fun h => ?_, fun ⟨v, h⟩ => by rw [h]⟩
    obtain ⟨i, v⟩ := u; obtain rfl : i = j := h; exact ⟨v, rfl⟩
  · exact n (((lz i u).1 h).symm.trans ((lz j u).1 h'))

/-- the signs of the box -/
def wb (s : Fin 3 → Bool) : EV 4 := vecCons 1 fun k => if s k then 1 else -1

theorem wb_ann {b : EV 4} {t : ℝ} (h : ∀ s, t + b ⬝ᵥ wb s = 0) : b = (-t) • Pi.single 0 1 := by
  have h1 := h ![true, true, true]; have h2 := h ![false, true, true]; have h3 := h ![true, false, true]; have h4 := h ![true, true, false]; have h5 := h ![false, false, false]
  simp [wb, dotProduct, Fin.sum_univ_four] at h1 h2 h3 h4 h5
  funext k; fin_cases k <;> simp <;> linarith

/-- the form of the vertex s -/
def wf (s : Fin 3 → Bool) : EV 4 := vecCons 3 fun k => if s k then -1 else 1

theorem wf_dot (s s' : Fin 3 → Bool) : wf s ⬝ᵥ wb s' = ∑ k, if s k = s' k then 0 else 2 := by
  rw [Fin.sum_univ_three]; simp only [wf, wb, dotProduct, Fin.sum_univ_four]
  simp only [cons_val_zero, show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl, show (3 : Fin 4) = Fin.succ 2 from rfl, cons_val_succ]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s' 0 <;> cases s' 1 <;> cases s' 2 <;> norm_num

theorem core_ext {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {M : J → M4} {φ : J → EV 4} {a : J → ℝ} (a0 : ∀ j, 0 < a j) (dt : ∀ j, (M j).det ≠ 0) (e0 : ∀ j, φ j ᵥ* M j = Pi.single 0 1)
    (lt : ∀ i j, i ≠ j → ∀ s, φ i ⬝ᵥ M j *ᵥ wb s < 1) : ExtM (Cn S) (lf (fun j _ => φ j) fun j _ => a j) fun _ j s => up 1 (M j *ᵥ wb s) := by
  have on : ∀ j s, φ j ⬝ᵥ M j *ᵥ wb s = 1 := fun j s => by rw [dotProduct_mulVec, e0, single_one_dotProduct]; rfl
  have ev : ∀ i j s, (a i • up 1 (-φ i)) ⬝ᵥ up 1 (M j *ᵥ wb s) = a i * (1 - φ i ⬝ᵥ M j *ᵥ wb s) := fun i j s => by
    rw [smul_dotProduct, up_dot, neg_dotProduct, smul_eq_mul]; ring
  refine ext_forms (V := fun _ => Fin 3 → Bool) (g := fun j s => up 1 (M j *ᵥ wb s)) (l := fun j => a j • up 1 (-φ j)) (q0 := up 1 0) J2 (fun j v => by rw [up_dot]; simp) ⟨fun j v => ?_, fun i j ij v => ?_⟩ (fun j D hD => ?_) fun j v => ?_
  · show (a j • up 1 (-φ j)) ⬝ᵥ _ = 0; rw [ev, on]; ring
  · show 0 < (a i • up 1 (-φ i)) ⬝ᵥ _; rw [ev]; exact mul_pos (a0 i) (sub_pos.2 (lt i j ij v))
  · have h : ∀ s, D 0 + (Fin.tail D ᵥ* M j) ⬝ᵥ wb s = 0 := fun s => by
      have := hD s
      rw [← up_eta D, up_dot, mul_one, dotProduct_mulVec] at this; exact this
    have k := wb_ann h
    rw [← e0 j, ← smul_vecMul] at k
    have k2 : Fin.tail D = (-(D 0)) • φ j := by
      have := congrArg (· ᵥ* (M j)⁻¹) k
      simpa only [vecMul_vecMul, mul_nonsing_inv _ (dt j).isUnit, vecMul_one] using this
    refine ⟨D 0 * (a j)⁻¹, ?_⟩
    rw [smul_smul, inv_mul_cancel_right₀ (a0 j).ne', up_smul, mul_one]
    conv_lhs => rw [← up_eta D, k2]
    rw [neg_smul, smul_neg]
  · have k : ∀ s, up 0 (wf v ᵥ* (M j)⁻¹) ⬝ᵥ up 1 (M j *ᵥ wb s) = ∑ k, if v k = s k then 0 else 2 := fun s => by
      rw [up_dot, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (dt j).isUnit, vecMul_one, wf_dot]; ring
    refine ⟨up 0 (wf v ᵥ* (M j)⁻¹), by rw [k]; simp, fun s hs => ?_⟩
    rw [k]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    exact Finset.sum_pos' (fun k _ => by split_ifs <;> norm_num) ⟨i, Finset.mem_univ i, by rw [if_neg (Ne.symm hi)]; norm_num⟩

end PT4.Jq

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs
public import Library.MarkedFacesJoint.OnePolytope

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The lemma `Stack`: an extension can be stacked.
Let X_y be the extension, F_j its marked facets, pairwise without a common vertex. The polar of X_y has the facets of X_y as its vertices, and no two marked ones are in a common facet. Cut its unmarked vertices and its edges between two unmarked vertices (`trE_pol`), and take the polar again. Vertices: w_G for each unmarked facet G, w_R for each ridge between two unmarked facets, all vertices a of X_y. Facets:
(1) the marked facets F_j, with the old vertices and the old form;
(2) for G and F_j with a common ridge: w_G and the vertices of G and F_j. The form of F_j is 0 at these old vertices and positive at w_G, so in each linear relation w_G has the coefficient 0: the relation is in the body j. A vertex of F_i in it is in F_i and in F_j, so i = j;
(3) simplices with exactly four vertices (`trE_four`); the forms that vanish on the four vertices are the multiples of one form, so the four vectors are independent (`fac_li`). The depth of the cuts is c(y) = 1/(I(y) K(y)) with I = 1 + the sum of the inverse values, K = 1 + the sum of the values of the forms at the vertices; this is continuous.

Notes on the statements. Compactness of S is not used; S can be empty. No cited theorem.

=== STATEMENTS
* stack, fac_li, dep_ct : The lemma `Stack`: an extension can be stacked. `stack : Stack`.
-/

/-! # Facets joint compact: stack

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp

/-- a facet of a cone in R^m with m - 1 rays: the rays are independent -/
theorem fac_li {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m} (P : Pol x l) (F : Φ) (h : Nat.card {v // l F ⬝ᵥ x v = 0} + 1 = m) : LinearIndependent ℝ fun v : {v // l F ⬝ᵥ x v = 0} => x v.1 := by
  classical
  have : Fintype {v // l F ⬝ᵥ x v = 0} := Fintype.ofFinite _
  let A : EV m →ₗ[ℝ] ({v // l F ⬝ᵥ x v = 0} → ℝ) := LinearMap.pi fun v => vd (x v.1)
  have k : LinearMap.ker A ≤ Submodule.span ℝ {l F} := fun z hz => by
    obtain ⟨c, hc⟩ := P.kf F z fun v hv => by rw [dotProduct_comm]; exact congrFun (LinearMap.mem_ker.1 hz) ⟨v, hv⟩
    rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have k1 := (Submodule.finrank_mono k).trans (finrank_span_le_card ({l F} : Set (EV m)))
  rw [Set.toFinset_singleton, Finset.card_singleton] at k1
  have r := A.finrank_range_add_finrank_ker
  have d : finrank ℝ ({v // l F ⬝ᵥ x v = 0} → ℝ) + 1 = m := by rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, h]
  rw [finrank_fin_fun] at r
  have top : LinearMap.range A = ⊤ := Submodule.eq_top_of_finrank_eq (by have := (LinearMap.range A).finrank_le; omega)
  rw [Fintype.linearIndependent_iff]
  intro b hb v
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 top (Pi.single v 1)
  have e : ∀ w : {v // l F ⬝ᵥ x v = 0}, z ⬝ᵥ x w.1 = (Pi.single v 1 : _ → ℝ) w := fun w => by rw [← hz, dotProduct_comm]; rfl
  have := congrArg (z ⬝ᵥ ·) hb
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero, e] at this
  simpa [Pi.single_apply] using this

section

variable {S : Type} [TopologicalSpace S]

theorem dot_ct {n : ℕ} {a b : S → EV n} (ha : ∀ i, Continuous fun y => a y i) (hb : ∀ i, Continuous fun y => b y i) : Continuous fun y => a y ⬝ᵥ b y := by
  simp only [dotProduct]; exact continuous_finsetSum _ fun i _ => (ha i).mul (hb i)

end

theorem dep_ct {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {S : Type} [TopologicalSpace S] {x : S → M ⊕ W → EV 5} {l : S → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y F v, l y F ⬝ᵥ x y v = 0 ↔ Z F v)
    (xr : ∀ v a, Continuous fun y => x y v a) (lr : ∀ f a, Continuous fun y => l y f a) : ∃ c : S → ℝ, Continuous c ∧ ∀ y, Dep (x y) (l y) Z (c y) := by
  classical
  let I : S → ℝ := fun y => 1 + ∑ F, ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹
  let K : S → ℝ := fun y => 1 + ∑ F, ∑ w, l y F ⬝ᵥ x y w
  have nn : ∀ y F w, 0 ≤ l y F ⬝ᵥ x y w := fun y => (P y).nn
  have i0 : ∀ y F w, 0 ≤ if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹ := fun y F w => by split_ifs; exacts [le_rfl, inv_nonneg.2 (nn y F w)]
  have I1 : ∀ y, 1 ≤ I y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun w _ => i0 y F w)
  have K1 : ∀ y, 1 ≤ K y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun w _ => nn y F w)
  have IK : ∀ y, 1 ≤ I y * K y := fun y => one_le_mul_of_one_le_of_one_le (I1 y) (K1 y)
  have lx : ∀ F w, Continuous fun y => l y F ⬝ᵥ x y w := fun F w => dot_ct (lr F) (xr w)
  refine ⟨fun y => (I y * K y)⁻¹, Continuous.inv₀ ((continuous_const.add (continuous_finsetSum _ fun F _ => continuous_finsetSum _ fun w _ => ?_)).mul (continuous_const.add (continuous_finsetSum _ fun F _ => continuous_finsetSum _ fun w _ => lx F w))) fun y => by have := IK y; exact ne_of_gt (by linarith), fun y => ⟨inv_pos.2 (by have := IK y; linarith), inv_le_one_of_one_le₀ (IK y), fun B hB w hw => ?_⟩⟩
  · by_cases h : Z F w
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact Continuous.inv₀ (lx F w) fun y k => h ((tab y F w).1 k)
  · obtain ⟨F, hF, hw'⟩ : ∃ F, (∀ v ∈ B, Z F v) ∧ ¬ Z F w := by by_contra k; push Not at k; exact hw (hB w k)
    have p1 : 0 < l y F ⬝ᵥ x y w := lt_of_le_of_ne (nn y F w) fun k => hw' ((tab y F w).1 k.symm)
    have a1 : l y F ⬝ᵥ x y w ≤ al (l y) Z B ⬝ᵥ x y w := by
      rw [al_dot]
      have := Finset.single_le_sum (f := fun F => if ∀ v ∈ B, Z F v then l y F ⬝ᵥ x y w else 0) (fun F _ => by split_ifs; exacts [nn y F w, le_rfl]) (Finset.mem_univ F)
      simp only [if_pos hF] at this; exact this
    have a2 : al (l y) Z ∅ ⬝ᵥ x y w ≤ K y := by
      rw [al_dot]
      refine le_trans (Finset.sum_le_sum fun F _ => ?_) (le_add_of_nonneg_left zero_le_one)
      rw [if_pos (by simp)]
      exact Finset.single_le_sum (f := fun w => l y F ⬝ᵥ x y w) (fun w _ => nn y F w) (Finset.mem_univ w)
    have a3 : (l y F ⬝ᵥ x y w)⁻¹ ≤ I y := by
      have b1 := Finset.single_le_sum (f := fun w => if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹) (fun w _ => i0 y F w) (Finset.mem_univ w)
      have b2 := Finset.single_le_sum (f := fun F => ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹) (fun F _ => Finset.sum_nonneg fun w _ => i0 y F w) (Finset.mem_univ F)
      simp only [if_neg hw'] at b1
      have : (l y F ⬝ᵥ x y w)⁻¹ ≤ ∑ F, ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹ := b1.trans b2
      show _ ≤ 1 + _; linarith
    refine le_trans ?_ a1
    have Ip : 0 < I y := by have := I1 y; linarith
    have Kp : 0 < K y := by have := K1 y; linarith
    rw [inv_mul_le_iff₀ (mul_pos Ip Kp)]
    have a4 : 1 ≤ I y * (l y F ⬝ᵥ x y w) := by have := mul_le_mul_of_nonneg_right a3 p1.le; rwa [inv_mul_cancel₀ p1.ne'] at this
    calc al (l y) Z ∅ ⬝ᵥ x y w ≤ K y := a2
      _ = 1 * K y := (one_mul _).symm
      _ ≤ (I y * (l y F ⬝ᵥ x y w)) * K y := mul_le_mul_of_nonneg_right a4 Kp.le
      _ = I y * K y * (l y F ⬝ᵥ x y w) := by ring

section

variable {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {S : Type} [TopologicalSpace S] {x : S → M ⊕ W → EV 5} {l : S → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} {c : S → ℝ}

theorem al_ct (lr : ∀ f a, Continuous fun y => l y f a) (B : Set (M ⊕ W)) (a : Fin 5) : Continuous fun y => Jc.al (l y) Z B a := by
  classical
  have : (fun y => Jc.al (l y) Z B a) = fun y => ∑ F, if ∀ w ∈ B, Z F w then l y F a else 0 := by
    funext y; unfold Jc.al; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun F _ => by split_ifs <;> rfl
  rw [this]
  exact continuous_finsetSum _ fun F _ => by split_ifs; exacts [lr F a, continuous_const]

theorem NN_ct (lr : ∀ f a, Continuous fun y => l y f a) (cr : Continuous c) (f : W ⊕ (EE Z ⊕ Φ)) (a : Fin 5) : Continuous fun y => NN (l y) Z (c y) f a := by
  rcases f with q0 | e | F
  · exact (al_ct lr _ a).sub ((cr.div_const _).mul (al_ct lr _ a))
  · exact (al_ct lr _ a).sub (((cr.pow 2).div_const _).mul (al_ct lr _ a))
  · exact lr F a

theorem N3_ct (lr : ∀ f a, Continuous fun y => l y f a) (cr : Continuous c) (f : W ⊕ (E2 Z ⊕ Φ)) (a : Fin 5) : Continuous fun y => N3 (l y) Z (c y) f a := by
  rcases f with q0 | e | F
  · exact NN_ct lr cr (.inl q0) a
  · exact NN_ct lr cr (.inr (.inl e.i)) a
  · exact lr F a

theorem x3_ct (xr : ∀ v a, Continuous fun y => x y v a) (lr : ∀ f a, Continuous fun y => l y f a) (cr : Continuous c) (i : M ⊕ (E1 Z ⊕ G3 Z)) (a : Fin 5) : Continuous fun y => x3 (x y) (l y) Z (c y) i a := by
  have d : ∀ f v, Continuous fun y => NN (l y) Z (c y) f ⬝ᵥ x y v := fun f v => dot_ct (NN_ct lr cr f) (xr v)
  rcases i with m | p | g
  · exact xr _ a
  · exact ((d _ _).mul (xr _ a)).add ((d _ _).neg.mul (xr _ a))
  · exact ((((d _ _).mul (d _ _)).sub ((d _ _).mul (d _ _))).mul (xr _ a)).add ((((d _ _).mul (d _ _)).sub ((d _ _).mul (d _ _))).mul (xr _ a)) |>.add ((((d _ _).mul (d _ _)).sub ((d _ _).mul (d _ _))).mul (xr _ a))

end

/-- **STACK** -/
theorem stack : Stack := by
  intro S _ _ _ J _ V _ l g ⟨A, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5⟩
  classical
  obtain ⟨Mk, mm⟩ : ∃ Mk : Set Φ, ∀ F, F ∈ Mk ↔ ∃ j, f j = F := ⟨Set.range f, fun _ => Iff.rfl⟩
  have hj : ∀ j, f j ∈ Mk := fun j => (mm _).2 ⟨j, rfl⟩
  have dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a, Z F a → Z F' a → F = F' := by
    intro F hF F' hF' a h h'
    obtain ⟨i, rfl⟩ := (mm _).1 hF; obtain ⟨j, rfl⟩ := (mm _).1 hF'
    by_contra n; exact q5 i j (fun k => n (k ▸ rfl)) a h h'
  have Pd : ∀ y, Pol (fun v => m y (nm Mk v)) (x y) := fun y => polar (P.pol y)
  have td : ∀ y a v, x y a ⬝ᵥ m y (nm Mk v) = 0 ↔ Zd Z Mk a v := fun y => ptab (P.tab y)
  have sep : Sep1 (Zd Z Mk) := psep dis
  have cm : ∀ (v : {F // F ∈ Mk} ⊕ {F // F ∉ Mk}) a, Continuous fun y => m y (nm Mk v) a := fun v => P.lr _
  have cx : ∀ w a, Continuous fun y => x y w a := fun w => P.xr w
  obtain ⟨c, cr, D⟩ := dep_ct Pd td cm cx
  have PI : ∀ y, Pol (N3 (x y) (Zd Z Mk) (c y)) (x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y)) := fun y => Pol.dual (trE_pol (Pd y) (td y) sep (D y))
  have tI : ∀ y j i, x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y) j ⬝ᵥ N3 (x y) (Zd Z Mk) (c y) i = 0 ↔ ZI Z Mk j i := fun y j i => by
    rw [dotProduct_comm]; exact (trE_tab (Pd y) (td y) (D y) i j).2
  have on : ∀ j a, Z (f j) a ↔ ∃ v, a = e j v := q3
  refine ⟨IX Z Mk, JX Z Mk, inferInstance, inferInstance, fun y => N3 (x y) (Zd Z Mk) (c y), fun y => x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y), ZI Z Mk, fun j v => .inr (.inr (e j v)), fun j => .inl ⟨f j, hj j⟩,
    ⟨PI, tI, fun i a => N3_ct cx cr i a, fun j a => x3_ct cm cx cr j a⟩, fun y j v => q1 y j v, fun y j => q2 y j, fun j w => ?_, fun j a b h => q4 j (Sum.inr_injective (Sum.inr_injective h)), fun i j n w h h' => ?_, fun F hF => ?_⟩
  · rcases w with q | r | a
    · exact ⟨fun h => h.elim, fun ⟨v, h⟩ => by cases h⟩
    · exact ⟨fun h => h.elim, fun ⟨v, h⟩ => by cases h⟩
    · constructor
      · intro h; obtain ⟨v, rfl⟩ := (on j a).1 h; exact ⟨v, rfl⟩
      · rintro ⟨v, h⟩; exact (on j a).2 ⟨v, Sum.inr_injective (Sum.inr_injective h)⟩
  · rcases w with q | r | a
    · exact h
    · exact h
    · exact q5 i j n a h h'
  · rcases F with ⟨F, hF'⟩ | p | g0
    · obtain ⟨j, rfl⟩ := (mm _).1 hF'; exact absurd rfl (hF j)
    · right
      obtain ⟨⟨q, ⟨F1, h1⟩⟩, cl⟩ := p
      obtain ⟨j, rfl⟩ := (mm _).1 h1
      have in2 : ∀ a, ZI Z Mk (.inr (.inl ⟨⟨q, ⟨f j, hj j⟩⟩, cl⟩)) (.inr (.inr a)) → Z (f j) a := fun a h => h.2
      have inq : ∀ q', ZI Z Mk (.inr (.inl ⟨⟨q, ⟨f j, hj j⟩⟩, cl⟩)) (.inl q') → q = q' := fun q' h => h
      refine ⟨j, fun i v h => ?_, fun y b hb s w hw => ?_⟩
      · by_contra n; exact q5 i j n _ ((on i _).2 ⟨v, rfl⟩) (in2 _ h)
      · -- the form of the marked facet j
        have fj : ∀ w', b w' ≠ 0 → w' ≠ .inl q → x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y) (.inl ⟨f j, hj j⟩) ⬝ᵥ N3 (x y) (Zd Z Mk) (c y) w' = 0 := fun w' h n => by
          rw [tI]
          rcases w' with q' | r | a
          · exact absurd (by rw [inq q' (hb _ h)]) n
          · exact hb _ h
          · exact in2 a (hb _ h)
        have bq : b (.inl q) = 0 := by
          have s' := congrArg (x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y) (.inl ⟨f j, hj j⟩) ⬝ᵥ ·) s
          simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at s'
          rw [Finset.sum_eq_single (.inl q) (fun w' _ n => by by_cases h : b w' = 0; exacts [by rw [h, zero_mul], by rw [fj w' h n, mul_zero]]) (fun h => absurd (Finset.mem_univ _) h)] at s'
          exact (mul_eq_zero.1 s').resolve_right fun h => (tI y _ _).1 h
        by_contra h
        rcases w with q' | r | a
        · exact h (by rw [← inq q' (hb _ h)]; exact bq)
        · exact hb _ h
        · obtain ⟨v, rfl⟩ := (on j a).1 (in2 a (hb _ h)); exact hw v rfl
    · left
      intro y
      have four := (congrArg (· + 1) (Nat.card_congr (Equiv.subtypeEquivRight fun i => tI y (.inr (.inr g0)) i))).trans (congrArg (· + 1) (trE_four g0))
      have li := fac_li (PI y) (.inr (.inr g0)) four
      exact li.comp (fun w : {w // ZI Z Mk (.inr (.inr g0)) w} => ⟨w.1, (tI y _ _).2 w.2⟩) fun a b h => Subtype.ext (congrArg (fun q => q.1) h)

end PT4.Jq

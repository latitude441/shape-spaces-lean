/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.SmallChanges

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Lemma 5.4, from continuous to explicit extensions.
Stack the family beyond all facets that are not marked, beyond the ridges and edges that are not in marked facets (polar of `trE_pol`; the constant is `dep_cls`). Then each facet list has rank at most 4 for each position of the unmarked vertices: a marked facet has no unmarked vertex; a pyramid has its base in two different hyperplanes and one more vertex; the other facets have 4 vertices. So `fam_near` holds with the marked vertices fixed. Replace the coordinates of the unmarked vertices by polynomials (compact S: Stone-Weierstrass, `poly_near`; d has a positive lower bound). The result is an explicit extension; use `extReal`.

Notes on the statements. `ApxN` is a hypothesis of `extRealC_of`, not an axiom. An approximation by `Expl` functions on S itself is FALSE for a distance that tends to 0: on the line the cube root is not near a function made with square roots at a distance 1/(1 + y^2) (hand witness: expansions at infinity in powers of y with 2-power denominators).

=== STATEMENTS
* ext_move, extRealK, ExtRealK, ApxN, extRealC_of : The proposition ApxN and the theorem extRealC_of, which has ApxN as a hypothesis in view, speak of a closed S; ApxN is not proved in this file. The end theorem uses only extRealK, for a compact S, which has no hypothesis of this kind.
* ext_apx : **an extension in the class F gives an explicit extension of the same lists**
-/

/-! # Facets joint compact: approximation

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Mf

/-! ## 1. The stacked family, in a class -/
theorem dep_cls {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {S : Type} {F0 : Set (S → ℝ)} (hF : FunCls F0) {x : S → M ⊕ W → EV 5} {l : S → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y F v, l y F ⬝ᵥ x y v = 0 ↔ Z F v)
    (xr : ∀ v, CV F0 fun y => x y v) (lr : ∀ f, CV F0 fun y => l y f) : ∃ c : S → ℝ, c ∈ F0 ∧ ∀ y, Dep (x y) (l y) Z (c y) := by
  classical
  let I : S → ℝ := fun y => 1 + ∑ F, ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹
  let K : S → ℝ := fun y => 1 + ∑ F, ∑ w, l y F ⬝ᵥ x y w
  have nn : ∀ y F w, 0 ≤ l y F ⬝ᵥ x y w := fun y => (P y).nn
  have i0 : ∀ y F w, 0 ≤ if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹ := fun y F w => by split_ifs; exacts [le_rfl, inv_nonneg.2 (nn y F w)]
  have I1' : ∀ y, 1 ≤ I y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun w _ => i0 y F w)
  have K1 : ∀ y, 1 ≤ K y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun w _ => nn y F w)
  have IK : ∀ y, 1 ≤ I y * K y := fun y => one_le_mul_of_one_le_of_one_le (I1' y) (K1 y)
  have lx : ∀ F w, (fun y => l y F ⬝ᵥ x y w) ∈ F0 := fun F w => (lr F).dot hF (xr w)
  refine ⟨fun y => (I y * K y)⁻¹, hF.inv _ (hF.mul _ (hF.add _ (cls_one hF) _ (PT4.Jl.cls_sum hF _ _ fun F _ => PT4.Jl.cls_sum hF _ _ fun w _ => ?_)) _ (hF.add _ (cls_one hF) _ (PT4.Jl.cls_sum hF _ _ fun F _ => PT4.Jl.cls_sum hF _ _ fun w _ => lx F w))) fun y => by have := IK y; exact ne_of_gt (by linarith), fun y => ⟨inv_pos.2 (by have := IK y; linarith), inv_le_one_of_one_le₀ (IK y), fun B hB w hw => ?_⟩⟩
  · by_cases h : Z F w
    · simp only [if_pos h]; exact cls_zero hF
    · simp only [if_neg h]; exact hF.inv _ (lx F w) fun y k => h ((tab y F w).1 k)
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
    have Ip : 0 < I y := by have := I1' y; linarith
    have Kp : 0 < K y := by have := K1 y; linarith
    rw [inv_mul_le_iff₀ (mul_pos Ip Kp)]
    have a4 : 1 ≤ I y * (l y F ⬝ᵥ x y w) := by have := mul_le_mul_of_nonneg_right a3 p1.le; rwa [inv_mul_cancel₀ p1.ne'] at this
    calc al (l y) Z ∅ ⬝ᵥ x y w ≤ K y := a2
      _ = 1 * K y := (one_mul _).symm
      _ ≤ (I y * (l y F ⬝ᵥ x y w)) * K y := mul_le_mul_of_nonneg_right a4 Kp.le
      _ = I y * K y * (l y F ⬝ᵥ x y w) := by ring

theorem al_cls {S V Φ : Type} [Fintype Φ] {F0 : Set (S → ℝ)} (hF : FunCls F0) {l : S → Φ → EV 5} {Z : Φ → V → Prop} (lr : ∀ f, CV F0 fun y => l y f) (B : Set V) : CV F0 fun y => al (l y) Z B := fun a => by
  classical
  have : (fun y => al (l y) Z B a) = fun y => ∑ F, if ∀ w ∈ B, Z F w then l y F a else 0 := by
    funext y; unfold PT4.Jc.al; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun F _ => by split_ifs <;> rfl
  rw [this]
  exact PT4.Jl.cls_sum hF _ _ fun F _ => by split_ifs; exacts [lr F a, cls_zero hF]

theorem N3_cls {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {S : Type} {F0 : Set (S → ℝ)} (hF : FunCls F0) {l : S → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} {c : S → ℝ} (lr : ∀ f, CV F0 fun y => l y f) (cr : c ∈ F0) (f : W ⊕ (E2 Z ⊕ Φ)) : CV F0 fun y => N3 (l y) Z (c y) f := by
  have q : ∀ n : ℕ, (fun _ : S => ((n : ℝ))⁻¹) ∈ F0 := fun n => hF.con _ (isAlgebraic_natCast n).inv
  rcases f with q0 | e | F
  · refine CV.sub hF (al_cls hF lr _) (CV.smul hF ?_ (al_cls hF lr _))
    simpa [div_eq_mul_inv] using hF.mul _ cr _ (q 8)
  · refine CV.sub hF (al_cls hF lr _) (CV.smul hF ?_ (al_cls hF lr _))
    simpa [div_eq_mul_inv, pow_two] using hF.mul _ (hF.mul _ cr _ cr) _ (q 64)
  · exact lr F

/-! ## 2. Ranks -/
theorem ker1 {l : EV 5} {z : EV 5} (h : l ⬝ᵥ z ≠ 0) : finrank ℝ (LinearMap.ker (vd l)) ≤ 4 := by
  have a : LinearMap.ker (vd l) < ⊤ := lt_top_iff_ne_top.2 fun k => h (by
    have : z ∈ LinearMap.ker (vd l) := by rw [k]; trivial
    exact this)
  have := Submodule.finrank_lt_finrank_of_lt a
  rw [finrank_top, finrank_fin_fun] at this; omega

theorem ker2 {A Φ : Type} [Fintype A] [Fintype Φ] {x : A → EV 5} {l : Φ → EV 5} (P : Pol x l) {f g : Φ} (n : g ≠ f) : finrank ℝ (LinearMap.ker (vd (l f)) ⊓ LinearMap.ker (vd (l g)) : Submodule ℝ (EV 5)) ≤ 3 := by
  by_contra k
  obtain ⟨i, hi⟩ := P.nz f
  have a := ker1 hi.ne'
  have e := Submodule.eq_of_le_of_finrank_le (inf_le_left : LinearMap.ker (vd (l f)) ⊓ LinearMap.ker (vd (l g)) ≤ LinearMap.ker (vd (l f))) (by omega)
  exact n (sub_eq P fun v hv => by
    have : x v ∈ LinearMap.ker (vd (l f)) := hv
    rw [← e] at this; exact this.2)

section

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)}

/-- each function f of the class F is, for each positive function d of the class, at most d from an explicit function -/
def Apx (E H : Finset (MvPolynomial s ℚ)) (F : Set (Basic E H → ℝ)) : Prop := ∀ f ∈ F, ∀ δ ∈ F, (∀ y, 0 < δ y) → ∃ f', Expl E H f' ∧ ∀ y, |f' y - f y| ≤ δ y

omit [Fintype s] in
/-- **THE UNMARKED VERTICES CAN BE MOVED.** An extension of g over S in the class F has finitely many coordinate functions h_i and a distance d > 0 in F: over each T -> S, functions p_i of a class G with |p_i - h_i| <= d give an extension of the same lists in G -/
theorem ext_move {S : Type} [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} {V : J → Type} {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} (X : ExtM F l g) :
    ∃ (I : Type) (_ : Fintype I) (h : I → S → ℝ) (δ : S → ℝ), (∀ i, h i ∈ F) ∧ δ ∈ F ∧ (∀ y, 0 < δ y) ∧ ∀ (T : Type) (θ : T → S) (G : Set (T → ℝ)), FunCls G → (∀ j v, CV G fun t => g (θ t) j v) → ∀ p : I → T → ℝ, (∀ i, p i ∈ G) → (∀ i t, |p i t - h i (θ t)| ≤ δ (θ t)) →
      ∃ l', ExtM G l' fun t => g (θ t) := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5⟩ := X
  let Mk : Set Φ := Set.range f
  have dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a, Z F a → Z F' a → F = F' := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ w h h'
    by_contra n
    exact q5 a b (fun q => n (q ▸ rfl)) w h h'
  have Pd : ∀ y, Pol (fun v => m y (nm Mk v)) (x y) := fun y => polar (P.pol y)
  have td : ∀ y a v, x y a ⬝ᵥ m y (nm Mk v) = 0 ↔ Zd Z Mk a v := fun y => ptab (P.tab y)
  have sep := psep dis
  obtain ⟨c, cr, D⟩ := dep_cls hF Pd td (fun v => P.lr _) P.xr
  let x1 : S → IX Z Mk → EV 5 := fun y => N3 (x y) (Zd Z Mk) (c y)
  let l1 : S → JX Z Mk → EV 5 := fun y => x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y)
  have P1 : ∀ y, Pol (x1 y) (l1 y) := fun y => Pol.dual (trE_pol (Pd y) (td y) sep (D y))
  have t1 : ∀ y j v, l1 y j ⬝ᵥ x1 y v = 0 ↔ ZI Z Mk j v := fun y j v => by rw [dotProduct_comm]; exact (trE_tab (Pd y) (td y) (D y) v j).2
  have xr1 : ∀ v, CV F fun y => x1 y v := fun v => N3_cls hF P.xr cr v
  have low : ∀ y (u : IX Z Mk → EV 5), (∀ v, mkd Z Mk v → u v = x1 y v) → ∀ j, ∃ B : Submodule ℝ (EV 5), (∀ v, ZI Z Mk j v → u v ∈ B) ∧ finrank ℝ B ≤ 4 := fun y u hu j => by
    have old : ∀ a, (∃ F ∈ Mk, Z F a) → u (.inr (.inr a)) = x y a := fun a h => hu _ ⟨a, rfl, h⟩
    rcases j with G | p | g
    · obtain ⟨i, hi⟩ := (P.pol y).nz G.1
      refine ⟨_, fun v hv => ?_, ker1 hi.ne'⟩
      rcases v with q | q | a
      · exact hv.elim
      · exact hv.elim
      · rw [old a ⟨G.1, G.2, hv⟩]; exact (P.tab y _ _).2 hv
    · refine ⟨(LinearMap.ker (vd (m y p.1.2.1)) ⊓ LinearMap.ker (vd (m y p.1.1.1))) ⊔ Submodule.span ℝ {u (.inl p.1.1)}, fun v hv => ?_, ?_⟩
      · rcases v with q | q | a
        · obtain rfl : p.1.1 = q := hv
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        · exact hv.elim
        · have h1 : Z p.1.1.1 a := hv.1
          have h2 : Z p.1.2.1 a := hv.2
          rw [old a ⟨_, p.1.2.2, h2⟩]
          exact Submodule.mem_sup_left ⟨(P.tab y _ _).2 h2, (P.tab y _ _).2 h1⟩
      · have a1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.ker (vd (m y p.1.2.1)) ⊓ LinearMap.ker (vd (m y p.1.1.1))) (Submodule.span ℝ {u (.inl p.1.1)})
        have a2 := ker2 (P.pol y) (f := p.1.2.1) (g := p.1.1.1) fun h => p.1.1.2 (h ▸ p.1.2.2)
        have a3 := rk1 (u (.inl p.1.1))
        omega
    · have : Fintype {v // ZI Z Mk (.inr (.inr g)) v} := Fintype.ofFinite _
      refine ⟨Submodule.span ℝ (Set.range fun v : {v // ZI Z Mk (.inr (.inr g)) v} => u v.1), fun v hv => Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩, ?_⟩
      have k : Nat.card {v // ZI Z Mk (.inr (.inr g)) v} = 4 := trE_four g
      rw [Nat.card_eq_fintype_card] at k
      exact (finrank_range_le_card (R := ℝ) fun v : {v // ZI Z Mk (.inr (.inr g)) v} => u v.1).trans k.le
  obtain ⟨d, δ, δF, δ0, hδ⟩ := fam_near hF P1 t1 xr1 (mkd Z Mk) low
  refine ⟨IX Z Mk × Fin 5, inferInstance, fun i y => x1 y i.1 i.2, δ, fun i => xr1 i.1 i.2, δF, δ0, fun T θ G hE gr p pe hp => ?_⟩
  let x' : T → IX Z Mk → EV 5 := fun t v => if mkd Z Mk v then x1 (θ t) v else fun a => p (v, a) t
  have K := fun t => hδ (θ t) (x' t) (fun v hv => if_pos hv) fun v a => by
    by_cases h : mkd Z Mk v
    · simp only [x', if_pos h, sub_self, abs_zero]; exact (δ0 _).le
    · simp only [x', if_neg h]; exact hp (v, a) t
  have old' : ∀ y j v, x' y (.inr (.inr (e j v))) = g (θ y) j v := fun y j v => by
    have h : mkd Z Mk (.inr (.inr (e j v))) := ⟨_, rfl, f j, ⟨j, rfl⟩, (q3 _ _).2 ⟨v, rfl⟩⟩
    simp only [x', if_pos h]; exact q1 (θ y) j v
  have xr' : ∀ v, CV G fun y => x' y v := fun v => by
    by_cases h : mkd Z Mk v
    · obtain ⟨a, rfl, _, ⟨j, rfl⟩, ha⟩ := h
      obtain ⟨w, rfl⟩ := (q3 j a).1 ha
      simp only [old']; exact gr j w
    · simp only [x', if_neg h]; exact fun a => pe (v, a)
  refine ⟨fun j y => nF (x' y) {v | ZI Z Mk (.inl ⟨f j, j, rfl⟩) v} (d (.inl ⟨f j, j, rfl⟩)), IX Z Mk, JX Z Mk, inferInstance, inferInstance, x', fun y j => nF (x' y) {v | ZI Z Mk j v} (d j), ZI Z Mk, fun j v => .inr (.inr (e j v)), fun j => .inl ⟨f j, j, rfl⟩,
    ⟨fun y => (K y).1, fun y => (K y).2, xr', fun j => nF_cls hE xr' _ _⟩, old', fun y j => rfl, fun j w => ?_, fun j a b h => q4 j (Sum.inr.inj (Sum.inr.inj h)), fun i j n w h h' => ?_⟩
  · rcases w with q | q | a
    · exact iff_of_false (fun h => h.elim) (by simp)
    · exact iff_of_false (fun h => h.elim) (by simp)
    · refine (q3 j a).trans ⟨fun ⟨v, h⟩ => ⟨v, by rw [h]⟩, fun ⟨v, h⟩ => ⟨v, Sum.inr.inj (Sum.inr.inj h)⟩⟩
  · rcases w with q | q | a
    · exact h.elim
    · exact h.elim
    · exact q5 i j n a h h'

/-- **AN EXTENSION IN THE CLASS F GIVES AN EXPLICIT EXTENSION OF THE SAME LISTS** -/
theorem ext_apx [Nonempty (Basic E H)] {F : Set (Basic E H → ℝ)} (hF : FunCls F) (ap : Apx E H F) {J : Type} {V : J → Type} {l : J → Basic E H → EV 5} {g : Basic E H → ∀ j, V j → EV 5} (gr : ∀ j v, CV {f | Expl E H f} fun y => g y j v) (X : ExtM F l g) :
    ∃ l', ExtM {f | Expl E H f} l' g := by
  obtain ⟨I, _, h, δ, h1, h2, h3, h4⟩ := ext_move hF X
  choose p pe hp using fun i => ap _ (h1 i) δ h2 h3
  exact h4 _ id _ (PT4.Jl.expl_cls E H) gr p pe hp

/-! ## 4. Compact S -/
theorem apx_cont (hS : IsCompact (Basic E H)) : Apx E H {f | Continuous f} := fun f hf δ hd d0 => by
  have : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 hS
  by_cases ne : Nonempty (Basic E H)
  · obtain ⟨y0, h0⟩ := hd.exists_forall_le' (x₀ := Classical.arbitrary _) (by simp [Filter.cocompact_eq_bot])
    obtain ⟨p, hp⟩ := poly_near hS hf (d0 y0)
    exact ⟨_, .reg (Reg.poly p), fun y => (hp y).le.trans (h0 y)⟩
  · exact ⟨fun _ => 0, .con (isAlgebraic_zero), fun y => (ne ⟨y⟩).elim⟩

end

/-- **LEMMA 5.4 FOR A COMPACT S**: a continuous extension of regular lists gives "realized" -/
def ExtRealK : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5),
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → ExtM {f | Continuous f} l g → RealizedM E H L g

/-- each class with the approximation -/
theorem extReal_apx {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {F : Set (Basic E H → ℝ)} (hF : FunCls F) (ap : Apx E H F) {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} {l : J → Basic E H → EV 5}
    (gr : ∀ j v, CV {f | Expl E H f} fun y => g y j v) (K : ∀ y j, Fac3 (L j) (g y j)) (X : ExtM F l g) : RealizedM E H L g := by
  have : Nonempty (Basic E H) := ne.to_subtype
  obtain ⟨l', X'⟩ := ext_apx hF ap gr X
  exact extReal s E H ne J J2 V L g l' K X'

theorem extRealK : ExtRealK := fun s _ E H ne cS J _ J2 V _ L g l gr K X => extReal_apx ne (PT4.Jl.cont_cls _) (apx_cont cS) J2 (fun j v a => .reg (gr j v a)) K X

/-- NASH APPROXIMATION ON A MODEL, a named hypothesis of the theorems that use it: S closed, finitely many continuous semialgebraic functions f_i and a positive one d; over a model of S there are regular functions at most d from the f_i -/
def ApxN : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), IsClosed (Basic E H) → ∀ (I : Type) [Fintype I] (f : I → Basic E H → ℝ) (δ : Basic E H → ℝ), (∀ i, f i ∈ CD (Basic E H)) → δ ∈ CD (Basic E H) → (∀ y, 0 < δ y) →
  ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ ∧ ∃ p : I → Basic E' H' → ℝ, (∀ i, Reg E' H' (p i)) ∧ ∀ i y, |p i y - f i (θ y)| ≤ δ (θ y)

/-- **LEMMA 5.4 FOR A CLOSED S**, from the approximation -/
theorem extRealC_of (A : ApxN) : ExtRealC := by
  intro s _ E H ne cl J _ J2 V _ L g l gr K X
  have : Nonempty (Basic E H) := ne.to_subtype
  obtain ⟨I, _, h, δ, h1, h2, h3, h4⟩ := ext_move (PT4.Jf.cd_cls _) X
  obtain ⟨s', _, E', H', θ, hθ, p, p1, p2⟩ := A s E H cl I h δ h1 h2 h3
  obtain ⟨l', X'⟩ := h4 _ θ _ (PT4.Jl.expl_cls E' H') (fun j v a => .reg (PT4.Jm.pullM hθ (gr j v a))) p (fun i => .reg (p1 i)) p2
  exact realModel s s' E H E' H' θ hθ J V L g (extReal s' E' H' ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩ J J2 V L _ l' (fun y => K _) X')

end PT4.Jp

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.TableFamily
public import Library.TwoFacetsJointAnyDim.FacetsOff
public import Library.TwoFacetsJoint.SlabTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lists that describe one cone twice: dual, cut, new point.
WORDS. `Lst x m Z`: vectors x_w that span R^n and lie in an open half space, forms m_f, each one not 0 on the list, m_f(x_w) >= 0, Z is the table of the zeros, and each vector with m_f >= 0 for all f is a nonnegative combination of the x_w. The lists can have superfluous members.
`cut`: let z = sum c_w x_w, h(z) >= 0, Sp = sum over h > 0 of c_w h(x_w), Sm = the sum over h < 0 of c_q |h(x_q)|, Sm <= Sp. If Sp = 0, all c_q are 0. Else z = sum_(h = 0) c_w x_w + sum_(h > 0) c_w (1 - Sm : Sp) x_w + sum_(q, w) (c_q c_w : Sp) (h(x_w) x_q - h(x_q) x_w).

Notes on the statements. One point y; for a family the table is the same for all y if the signs of h are the same. No cited theorem.

=== STATEMENTS
* sw, cut, pol : Lists that describe one cone twice: dual, cut, new point.
* face : a form that is nonnegative on the list: the common zeros of its forms are its zeros
* lst_of : a polytope cone is a list
-/

/-! # Two faces meeting: lists

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fac

export PT4.Jq (InC)

end PT4.Fac

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Jq

section

variable {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ]

structure Lst (x : W → EV n) (m : Φ → EV n) (Z : Φ → W → Prop) : Prop where
  nn : ∀ f w, 0 ≤ m f ⬝ᵥ x w
  tb : ∀ f w, m f ⬝ᵥ x w = 0 ↔ Z f w
  pos : ∃ l : EV n, ∀ w, 0 < l ⬝ᵥ x w
  sp : Submodule.span ℝ (Set.range x) = ⊤
  nz : ∀ f, ∃ w, ¬ Z f w
  co : ∀ z, (∀ f, 0 ≤ m f ⬝ᵥ z) → InC x z

variable {x : W → EV n} {m : Φ → EV n} {Z : Φ → W → Prop}

theorem Lst.gt (P : Lst x m Z) {f w} (h : ¬ Z f w) : 0 < m f ⬝ᵥ x w := lt_of_le_of_ne (P.nn f w) fun q => h ((P.tb f w).1 q.symm)

theorem Lst.pt (P : Lst x m Z) : ∀ z, (∀ f, m f ⬝ᵥ z = 0) → z = 0 := pt0 P.pos P.co

theorem Lst.x0 (P : Lst x m Z) (w) : x w ≠ 0 := fun q => by obtain ⟨l, hl⟩ := P.pos; have := hl w; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this

/-- the interior vector -/
theorem Lst.inn (P : Lst x m Z) (f) : 0 < m f ⬝ᵥ ∑ w, x w := by
  obtain ⟨w, hw⟩ := P.nz f
  rw [dotProduct_sum]; exact Finset.sum_pos' (fun v _ => P.nn f v) ⟨w, Finset.mem_univ w, P.gt hw⟩

theorem Lst.sw (P : Lst x m Z) : Lst m x fun w f => Z f w where
  nn w f := by rw [dotProduct_comm]; exact P.nn f w
  tb w f := by rw [dotProduct_comm]; exact P.tb f w
  pos := ⟨∑ w, x w, fun f => by rw [dotProduct_comm]; exact P.inn f⟩
  sp := by
    by_contra k
    obtain ⟨φ, h0, h1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
    have e : ∀ z, φ z = z ⬝ᵥ dv φ := fun z => by rw [dotProduct_comm, dv_dot]
    have : dv φ = 0 := P.pt _ fun f => by rw [← e]; exact h1 (Submodule.subset_span ⟨f, rfl⟩)
    exact h0 (LinearMap.ext fun z => by rw [e, this, dotProduct_zero]; rfl)
  nz w := by
    by_contra k; push Not at k
    exact P.x0 w (P.pt _ fun f => (P.tb f w).2 (k f))
  co := gen (sp0 P.sp) (fun f w => by rw [dotProduct_comm]; exact P.nn f w) fun u u0 hu => by
    obtain ⟨f, -, h2⟩ := up2 P.nn P.tb P.sp P.co u0 hu
    obtain ⟨w, hw⟩ := P.nz f
    exact ⟨f, fun w q => by rw [dotProduct_comm]; exact (P.tb f w).2 (h2 w q), w, by rw [dotProduct_comm]; exact P.gt hw⟩

/-- a form that is nonnegative on the list: the common zeros of its forms are its zeros -/
theorem Lst.face (P : Lst x m Z) {ψ : EV n} (h : ∀ w, 0 ≤ ψ ⬝ᵥ x w) {w : W} (hw : ∀ f, (∀ v, ψ ⬝ᵥ x v = 0 → Z f v) → Z f w) : ψ ⬝ᵥ x w = 0 := by
  obtain ⟨b, b0, hb⟩ := P.sw.co ψ fun w => by rw [dotProduct_comm]; exact h w
  have e : ∀ v, ψ ⬝ᵥ x v = ∑ f, b f * (m f ⬝ᵥ x v) := fun v => by rw [hb, sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => smul_dotProduct _ _ _
  rw [e]
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases q : b f = 0
  · rw [q, zero_mul]
  · rw [(P.tb f w).2 (hw f fun v hv => ?_), mul_zero]
    rw [e] at hv
    exact (P.tb f v).1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun g _ => mul_nonneg (b0 g) (P.nn g v)).1 hv f (Finset.mem_univ f))).resolve_left q)

/-! ## The cut -/
/-- the signs of h: N the list with h < 0, O the list with h = 0 -/
structure Sgn (x : W → EV n) (h : EV n) (N O : W → Prop) : Prop where
  neg : ∀ w, h ⬝ᵥ x w < 0 ↔ N w
  zer : ∀ w, h ⬝ᵥ x w = 0 ↔ O w

theorem Sgn.gt {h : EV n} {N O : W → Prop} (S : Sgn x h N O) {w} (h1 : ¬ N w) (h2 : ¬ O w) : 0 < h ⬝ᵥ x w := lt_of_le_of_ne (not_lt.1 fun q => h1 ((S.neg w).1 q)) fun q => h2 ((S.zer w).1 q.symm)

/-- the new names -/
abbrev CW (N O : W → Prop) : Type := {w // ¬ N w} ⊕ {q // N q} × {w // ¬ N w ∧ ¬ O w}

/-- the point of h = 0 on a segment -/
def cp (x : W → EV n) (h : EV n) (q w : W) : EV n := (h ⬝ᵥ x w) • x q - (h ⬝ᵥ x q) • x w

def cx (x : W → EV n) (h : EV n) (N O : W → Prop) : CW N O → EV n := Sum.elim (fun w => x w.1) fun p => cp x h p.1.1 p.2.1

def cm (m : Φ → EV n) (h : EV n) : Option Φ → EV n := fun o => o.elim h m

def cZ (Z : Φ → W → Prop) (N O : W → Prop) : Option Φ → CW N O → Prop
  | some f, .inl w => Z f w.1
  | some f, .inr p => Z f p.1.1 ∧ Z f p.2.1
  | none, .inl w => O w.1
  | none, .inr _ => True

open Classical in
theorem Lst.cut (P : Lst x m Z) {h : EV n} {N O : W → Prop} (S : Sgn x h N O) (hp : ∃ w, ¬ N w ∧ ¬ O w) : Lst (cx x h N O) (cm m h) (cZ Z N O) := by
  have dp : ∀ (u : EV n) (q w : W), u ⬝ᵥ cp x h q w = (h ⬝ᵥ x w) * (u ⬝ᵥ x q) + -(h ⬝ᵥ x q) * (u ⬝ᵥ x w) := fun u q w => by
    rw [cp, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have p1 : ∀ p : {q // N q} × {w // ¬ N w ∧ ¬ O w}, 0 < h ⬝ᵥ x p.2.1 ∧ 0 < -(h ⬝ᵥ x p.1.1) := fun p => ⟨S.gt p.2.2.1 p.2.2.2, by have := (S.neg _).2 p.1.2; linarith⟩
  have T : ∀ f w, 0 ≤ cm m h f ⬝ᵥ cx x h N O w ∧ (cm m h f ⬝ᵥ cx x h N O w = 0 ↔ cZ Z N O f w) := by
    rintro (_ | f) (w | p)
    · exact ⟨not_lt.1 fun q => w.2 ((S.neg _).1 q), S.zer _⟩
    · have : h ⬝ᵥ cp x h p.1.1 p.2.1 = 0 := by rw [dp]; ring
      exact ⟨this.ge, iff_of_true this trivial⟩
    · exact ⟨P.nn _ _, P.tb _ _⟩
    · have a := mul_nonneg (p1 p).1.le (P.nn f p.1.1)
      have b := mul_nonneg (p1 p).2.le (P.nn f p.2.1)
      show 0 ≤ m f ⬝ᵥ cp x h p.1.1 p.2.1 ∧ (m f ⬝ᵥ cp x h p.1.1 p.2.1 = 0 ↔ _)
      rw [dp]
      refine ⟨add_nonneg a b, ⟨fun q => ⟨(P.tb _ _).1 ?_, (P.tb _ _).1 ?_⟩, fun q => by rw [(P.tb _ _).2 q.1, (P.tb _ _).2 q.2]; ring⟩⟩
      · exact (mul_eq_zero.1 (le_antisymm (by linarith) a)).resolve_left (p1 p).1.ne'
      · exact (mul_eq_zero.1 (le_antisymm (by linarith) b)).resolve_left (p1 p).2.ne'
  obtain ⟨w0, hw0⟩ := hp
  refine ⟨fun f w => (T f w).1, fun f w => (T f w).2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := P.pos
    refine ⟨l, ?_⟩
    rintro (w | p)
    · exact hl _
    · show 0 < l ⬝ᵥ cp x h p.1.1 p.2.1
      rw [dp]; exact add_pos (mul_pos (p1 p).1 (hl _)) (mul_pos (p1 p).2 (hl _))
  · rw [eq_top_iff, ← P.sp, Submodule.span_le]
    have s0 : ∀ w, ¬ N w → x w ∈ Submodule.span ℝ (Set.range (cx x h N O)) := fun w hw => Submodule.subset_span ⟨.inl ⟨w, hw⟩, rfl⟩
    rintro _ ⟨q, rfl⟩
    by_cases hq : N q
    · have h1 : cp x h q w0 ∈ Submodule.span ℝ (Set.range (cx x h N O)) := Submodule.subset_span ⟨.inr (⟨q, hq⟩, ⟨w0, hw0⟩), rfl⟩
      have p0 := S.gt hw0.1 hw0.2
      have e : x q = (h ⬝ᵥ x w0)⁻¹ • (cp x h q w0 + (h ⬝ᵥ x q) • x w0) := by rw [cp, sub_add_cancel, smul_smul, inv_mul_cancel₀ p0.ne', one_smul]
      show x q ∈ _
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (s0 _ hw0.1)))
    · exact s0 _ hq
  · rintro (_ | f)
    · exact ⟨.inl ⟨w0, hw0.1⟩, hw0.2⟩
    · obtain ⟨w, hw⟩ := P.nz f
      by_cases hq : N w
      · exact ⟨.inr (⟨w, hq⟩, ⟨w0, hw0⟩), fun q => hw q.1⟩
      · exact ⟨.inl ⟨w, hq⟩, hw⟩
  · intro z hz
    obtain ⟨c, c0, hc⟩ := P.co z fun f => hz (some f)
    have hz0 : 0 ≤ h ⬝ᵥ z := hz none
    let A : ℝ := ∑ w : {w // ¬ N w ∧ ¬ O w}, c w.1 * (h ⬝ᵥ x w.1)
    let B : ℝ := ∑ q : {q // N q}, c q.1 * -(h ⬝ᵥ x q.1)
    have spl : ∀ {M : Type} [AddCommMonoid M] (F : W → M), ∑ w, F w = ∑ w : {w // ¬ N w}, F w.1 + ∑ q : {q // N q}, F q.1 := fun F => by
      rw [add_comm]; convert (Fintype.sum_subtype_add_sum_subtype N F).symm
    have spl2 : ∀ {M : Type} [AddCommMonoid M] (F : W → M), (∀ w, O w → F w = 0) → ∑ w : {w // ¬ N w}, F w.1 = ∑ w : {w // ¬ N w ∧ ¬ O w}, F w.1 := fun F hF => by
      refine (Fintype.sum_of_injective (fun w : {w // ¬ N w ∧ ¬ O w} => (⟨w.1, w.2.1⟩ : {w // ¬ N w})) (fun a b q => Subtype.ext (congrArg (fun z : {w // ¬ N w} => z.1) q)) _ _ (fun w hw => ?_) fun _ => rfl).symm
      exact hF _ (by by_contra q; exact hw ⟨⟨w.1, w.2, q⟩, rfl⟩)
    have A0 : ∀ w : {w // ¬ N w ∧ ¬ O w}, 0 ≤ c w.1 * (h ⬝ᵥ x w.1) := fun w => mul_nonneg (c0 _) (S.gt w.2.1 w.2.2).le
    have B0 : ∀ q : {q // N q}, 0 ≤ c q.1 * -(h ⬝ᵥ x q.1) := fun q => mul_nonneg (c0 _) (by have := (S.neg _).2 q.2; linarith)
    have AB : B ≤ A := by
      have : h ⬝ᵥ z = A - B := by
        rw [hc, dotProduct_sum, spl]
        simp only [dotProduct_smul, smul_eq_mul]
        rw [spl2 (fun w => c w * (h ⬝ᵥ x w)) fun w hw => by rw [(S.zer w).2 hw, mul_zero], sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun q _ => by ring
      linarith
    have B1 : 0 ≤ B := Finset.sum_nonneg fun q _ => B0 q
    rcases (B1.trans AB).eq_or_lt with a | a
    · have cq : ∀ q : {q // N q}, c q.1 = 0 := fun q => by
        have b : B = 0 := le_antisymm (by linarith) B1
        exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => B0 q).1 b q (Finset.mem_univ q))).resolve_right (by have := (S.neg _).2 q.2; linarith)
      refine ⟨Sum.elim (fun w => c w.1) fun _ => 0, ?_, ?_⟩
      · rintro (w | p); exacts [c0 _, le_rfl]
      · rw [Fintype.sum_sum_type, hc, spl]
        congr 1
        rw [Finset.sum_eq_zero fun q _ => by rw [cq, zero_smul]]
        exact (Finset.sum_eq_zero fun p _ => zero_smul ℝ _).symm
    · refine ⟨Sum.elim (fun w => if O w.1 then c w.1 else c w.1 * (1 - B / A)) fun p => c p.1.1 * c p.2.1 / A, ?_, ?_⟩
      · rintro (w | p)
        · show 0 ≤ ite _ _ _
          split_ifs
          exacts [c0 _, mul_nonneg (c0 _) (by have := (div_le_one a).2 AB; linarith)]
        · exact div_nonneg (mul_nonneg (c0 _) (c0 _)) a.le
      · rw [Fintype.sum_sum_type]
        have e1 : ∑ w : {w // ¬ N w}, (if O w.1 then c w.1 else c w.1 * (1 - B / A)) • x w.1 = ∑ w : {w // ¬ N w}, c w.1 • x w.1 - ∑ w : {w // ¬ N w ∧ ¬ O w}, (c w.1 * (B / A)) • x w.1 := by
          rw [← spl2 (fun w => (if O w then 0 else c w * (B / A)) • x w) (fun w hw => by rw [ite_eq_left hw, zero_smul]) |>.trans (Finset.sum_congr rfl fun w _ => by rw [ite_eq_right w.2.2]), ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs
          · rw [zero_smul, sub_zero]
          · rw [← sub_smul]; congr 1; ring
        have e2 : ∑ p : {q // N q} × {w // ¬ N w ∧ ¬ O w}, (c p.1.1 * c p.2.1 / A) • cp x h p.1.1 p.2.1 = ∑ q : {q // N q}, c q.1 • x q.1 + ∑ w : {w // ¬ N w ∧ ¬ O w}, (c w.1 * (B / A)) • x w.1 := by
          have s : ∀ (q w : W), (c q * c w / A) • cp x h q w = ((c w * (h ⬝ᵥ x w)) * (c q / A)) • x q + ((c q * -(h ⬝ᵥ x q)) * (c w / A)) • x w := fun q w => by
            rw [cp, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2 <;> ring
          simp only [s]
          rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
          congr 1
          · refine Finset.sum_congr rfl fun q _ => ?_
            show ∑ y : {w // ¬ N w ∧ ¬ O w}, ((c y.1 * (h ⬝ᵥ x y.1)) * (c q.1 / A)) • x q.1 = _
            rw [← Finset.sum_smul, ← Finset.sum_mul]
            congr 1
            show A * (c q.1 / A) = _
            field_simp
          · refine Finset.sum_congr rfl fun w _ => ?_
            show ∑ y : {q // N q}, ((c y.1 * -(h ⬝ᵥ x y.1)) * (c w.1 / A)) • x w.1 = _
            rw [← Finset.sum_smul, ← Finset.sum_mul]
            congr 1
            show B * (c w.1 / A) = _
            ring
        show z = _ + ∑ p : {q // N q} × {w // ¬ N w ∧ ¬ O w}, (c p.1.1 * c p.2.1 / A) • cp x h p.1.1 p.2.1
        refine Eq.trans ?_ (congrArg₂ (· + ·) e1 e2).symm
        rw [hc, spl]; abel

/-! ## The polytope of a list -/
/-- the members with maximal zero sets -/
theorem Lst.pol (P : Lst x m Z) {A : Finset W} {B : Finset Φ} (A1 : ∀ w ∈ A, Mx (fun w f => Z f w) w) (A2 : ∀ w, Mx (fun w f => Z f w) w → ∃ w' ∈ A, ∀ f, Z f w' ↔ Z f w) (A3 : ∀ w ∈ A, ∀ w' ∈ A, (∀ f, Z f w ↔ Z f w') → w = w')
    (B1 : ∀ f ∈ B, Mx Z f) (B2 : ∀ f, Mx Z f → ∃ f' ∈ B, ∀ w, Z f' w ↔ Z f w) (B3 : ∀ f ∈ B, ∀ f' ∈ B, (∀ w, Z f w ↔ Z f' w) → f = f') : Pol (fun w : A => x w.1) fun f : B => m f.1 :=
  cone_pol P.nn P.tb P.pos P.sp P.nz P.co A1 A2 A3 B1 B2 B3

/-- a polytope cone is a list -/
theorem lst_of (P : Pol x m) (tb : ∀ f w, m f ⬝ᵥ x w = 0 ↔ Z f w) : Lst x m Z where
  nn := P.nn
  tb := tb
  pos := P.pos
  sp := by
    by_contra k
    obtain ⟨φ, h0, h1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
    obtain ⟨p, hp⟩ := PT4.Dd.inner_vec P
    have e : ∀ z, φ z = dv φ ⬝ᵥ z := fun z => (dv_dot _ _).symm
    have v0 : ∀ w, dv φ ⬝ᵥ x w = 0 := fun w => by rw [← e]; exact h1 (Submodule.subset_span ⟨w, rfl⟩)
    refine h0 (LinearMap.ext fun z => ?_)
    -- p + t z and p are combinations of the vectors
    obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ f, 0 ≤ m f ⬝ᵥ (p + t • z) := by
      obtain ⟨N, hN⟩ := (Set.finite_range fun f => -(m f ⬝ᵥ z) / (m f ⬝ᵥ p)).bddAbove
      refine ⟨(|N| + 1)⁻¹, by positivity, fun f => ?_⟩
      have a := hN ⟨f, rfl⟩
      have b := hp f
      simp only [div_le_iff₀ b] at a
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have c : 0 < (|N| + 1)⁻¹ := by positivity
      have d : (|N| + 1)⁻¹ * (|N| + 1) = 1 := inv_mul_cancel₀ (by positivity)
      have e : N * (m f ⬝ᵥ p) ≤ (|N| + 1) * (m f ⬝ᵥ p) := mul_le_mul_of_nonneg_right (by linarith [le_abs_self N]) b.le
      have g : -(m f ⬝ᵥ z) ≤ (|N| + 1) * (m f ⬝ᵥ p) := a.trans e
      have k := mul_le_mul_of_nonneg_left g c.le
      rw [← mul_assoc, d, one_mul] at k
      linarith
    have z0 : ∀ z, (∀ f, 0 ≤ m f ⬝ᵥ z) → dv φ ⬝ᵥ z = 0 := fun z hz => by
      obtain ⟨c, -, hc⟩ := P.comp z hz
      rw [hc, dotProduct_sum]; exact Finset.sum_eq_zero fun w _ => by rw [dotProduct_smul, v0, smul_zero]
    have a := z0 _ ht
    rw [dotProduct_add, z0 p fun f => (hp f).le, zero_add, dotProduct_smul, smul_eq_mul] at a
    rw [e]; exact (mul_eq_zero.1 a).resolve_left t0.ne'
  nz f := by obtain ⟨w, hw⟩ := P.nz f; exact ⟨w, fun q => hw.ne' ((tb f w).2 q)⟩
  co := P.comp

end

end PT4.Fac

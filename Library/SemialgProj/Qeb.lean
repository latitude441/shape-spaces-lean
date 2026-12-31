/-
Copyright (c) 2026 Yu Wang and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: Copyright (c) 2026 W. J. Cahill.

Third-party file (Section 4 (b) of the licence: it is a changed copy).
Source: github.com/google-deepmind/formal-papers-2026, folder arxiv/2610.14975/Papers/arxiv_2610_14975/LinearStochastic, commit 323bbda9bfb64f20e1ae0644f2d8414d417c4d35,
the files RealQECellComposition, RealQEGapIntervals, RealQETableRefinement, RealQEProjectionCorrectness.
Changed: the files are joined into one file, only the declarations that are used are kept, the module keywords are removed, the import lines are new, one case name is changed, and
comments are added.

Attribution in the source: adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang. The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/) and is provided without
warranties. The mathematical statements and proofs are expressed in Lean 4.
-/
module

public import Library.SemialgProj.Qea

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The sign diagram of a finite family of polynomials in one variable is determined by the signs of finitely many coefficients (Cohen-Hormander).

Take a member P of the largest degree in the variable. Replace it by its derivative, the pseudo-remainders of P by the other members and its tail without the leading term (`lowerFamily`); this ends (Dershowitz-Manna order of the degrees). `projectionCoefficients` = the leading coefficients that are met. If two specializations f, g of the coefficients give the same signs to all of them, then the sign diagram of the lower family is the same for f and g; at a root of a lower member the sign of P is the sign of a pseudo-remainder (times a known sign); between two such roots P is monotone; so the diagram of P is the same also (`projection_sign_table`).

Notes on the statements. R is ANY commutative ring and f, g : R ->+* the reals are any ring maps. So the theorem can be used with R = polynomials over the rationals.

=== STATEMENTS
* addPolynomialTable, projection_sign_table, projection_sign_witness : Let R be a commutative ring, qs a finite list of polynomials in one variable over R, and f, g ring homomorphisms from R to the reals. If f(c) and g(c) have the same sign (zero, positive, negative) for each c in the finite list `projectionCoefficients qs`, then the two lists of real polynomials that f and g make of qs have the same ordered sign table (`projection_sign_table`); so for each real x there is a real y such that for each P in qs the value of P at x under f and the value of P at y under g have the same sign (`projection_sign_witness`).
* increasing_cell_positive_iff : An increasing polynomial attains a positive value in a bounded open cell exactly when its right endpoint value is positive.
* increasing_cell_negative_iff : The analogous negative-value test uses the left endpoint.
* increasing_cells_transfer : Two increasing cells with matching endpoint signs realize exactly the same three signs. This is the bounded-cell high-degree reconstruction step.
* eventually_sign_leading : Full three-sign behavior at positive infinity, including the zero polynomial.
* increasing_right_cells_transfer : A right ray is reduced to a proved bounded-cell transfer by taking actual far-right endpoints whose signs are determined by the leading coefficients.
* increasing_left_cells_transfer : Matching reflected leading coefficients supply the corresponding negative infinity signs, completing the left-ray reconstruction.
* increasing_line_transfer : With no finite boundary cuts, both infinity signs produce a bounded window and hence the whole-line higher-degree transfer.
* projected_coeff_signs : Agreement on the concrete finite projection family forces agreement of every input coefficient, including coefficients exposed by parameter degree drops.
* projected_support_eq : Equal finite projected signs force equal specialized supports, hence equal actual degrees even when symbolic leading coefficients disappear.
* boundary_signs_transfer : Degree drops of a boundary polynomial are resolved inside the actual recursive family before the pseudo-remainder identity is applied in either specialization.
* position_iff_bounds : The same nearest-cut description works in every corresponding target cut set.
* increasing_position_transfer : Complete increasing-cell transfer, stated directly in terms of ordered cuts. The four bounded/unbounded cases are obtained from the constructed finite bounds.
* same_position_signs_of_roots_subset : Extra cuts do not destroy the constant-sign property of the true root cells.
* refined_cut_mem : A value/sign correspondence carries a source refined cut to a target refined cut.
* old_cut : Every old cut is fixed to its prescribed old correspondent.
* base_position : A refined point/gap correspondence also preserves the old cut position.
* position_ordConnected : The refined position classes are convex, including singleton root classes.
* zero_iff : Root/zero equivalence on every refined position class follows from actual root membership and the proved refined-cut signs.
* strictMonoOn_position : Monotonicity on an entire position cell follows from its actual derivative sign.
* signs_on_positions : The assembled refined cuts determine all the new point/gap signs. Root-free old cells use IVT sign constancy; cells containing a new root use derivative monotonicity and its transported order.
* constant_family_roots_empty : Constant families have no real root cuts, including identically zero members.
-/

/-! # Semialg proj: qeb

An extract: this file holds only a part of the declarations of a larger file. -/

namespace Papers.arxiv_2610_14975

section

open _root_.Set

noncomputable section

namespace LinearStochastic.RealQECellComposition

open Polynomial Set RealQESignCells RealQEFiniteCells RealQEProjection RealQERecursiveProjection

/-- An increasing polynomial attains a positive value in a bounded open cell
exactly when its right endpoint value is positive. -/
theorem increasing_cell_positive_iff (P : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x) :
    (∃ x ∈ Ioo a b, 0 < P.eval x) ↔ 0 < P.eval b := by
  constructor
  · rintro ⟨x,hx,hp⟩
    exact hp.trans ((strictMonoOn_cell P a b hd) ⟨hx.1.le,hx.2.le⟩
      (right_mem_Icc.mpr hab.le) hx.2)
  · intro hb
    rcases increasing_cell_trichotomy P a b hab hd with h | h | h
    · obtain ⟨x,hax,hxb⟩ := exists_between hab
      exact ⟨x,⟨hax,hxb⟩,h.2 x ⟨hax,hxb⟩⟩
    · exact False.elim (not_lt_of_ge h.1 hb)
    · obtain ⟨_,_,r,hr,_,_,hright,_⟩ := h
      obtain ⟨x,hrx,hxb⟩ := exists_between hr.2
      exact ⟨x,⟨hr.1.trans hrx,hxb⟩,hright x ⟨hrx,hxb⟩⟩

/-- The analogous negative-value test uses the left endpoint. -/
theorem increasing_cell_negative_iff (P : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x) :
    (∃ x ∈ Ioo a b, P.eval x < 0) ↔ P.eval a < 0 := by
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ((strictMonoOn_cell P a b hd) (left_mem_Icc.mpr hab.le)
      ⟨hx.1.le,hx.2.le⟩ hx.1).trans hn
  · intro ha
    rcases increasing_cell_trichotomy P a b hab hd with h | h | h
    · exact False.elim (not_lt_of_ge h.1 ha)
    · obtain ⟨x,hax,hxb⟩ := exists_between hab
      exact ⟨x,⟨hax,hxb⟩,h.2 x ⟨hax,hxb⟩⟩
    · obtain ⟨_,_,r,hr,_,hleft,_,_⟩ := h
      obtain ⟨x,hax,hxr⟩ := exists_between hr.1
      exact ⟨x,⟨hax,hxr.trans hr.2⟩,hleft x ⟨hax,hxr⟩⟩

/-- Two increasing cells with matching endpoint signs realize exactly the same
three signs. This is the bounded-cell high-degree reconstruction step. -/
theorem increasing_cells_transfer (P Q : ℝ[X]) (a b c d : ℝ)
    (hab : a < b) (hcd : c < d)
    (hP : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x)
    (hQ : ∀ y ∈ Ioo c d, 0 < Q.derivative.eval y)
    (hac : SameSign (P.eval a) (Q.eval c)) (hbd : SameSign (P.eval b) (Q.eval d)) :
    ∀ x ∈ Ioo a b, ∃ y ∈ Ioo c d, SameSign (P.eval x) (Q.eval y) := by
  intro x hx
  rcases lt_trichotomy (P.eval x) 0 with hn | hz | hp
  · have ha := (increasing_cell_negative_iff P a b hab hP).mp ⟨x,hx,hn⟩
    obtain ⟨y,hy,hyn⟩ := (increasing_cell_negative_iff Q c d hcd hQ).mpr (hac.neg_iff.mp ha)
    exact ⟨y,hy,⟨by simp [ne_of_lt hn,ne_of_lt hyn],by simp [not_lt_of_gt hn,not_lt_of_gt hyn]⟩⟩
  · have hm := strictMonoOn_cell P a b hP
    have ha : P.eval a < 0 := by
      simpa only [hz] using hm (left_mem_Icc.mpr hab.le) ⟨hx.1.le,hx.2.le⟩ hx.1
    have hb : 0 < P.eval b := by
      simpa only [hz] using hm ⟨hx.1.le,hx.2.le⟩ (right_mem_Icc.mpr hab.le) hx.2
    obtain ⟨y,⟨hy,hyz⟩,_⟩ := (increasing_cell_root_iff Q c d hcd hQ).mpr
      ⟨hac.neg_iff.mp ha,hbd.2.mp hb⟩
    exact ⟨y,hy,by simp only [hz,hyz]; exact SameSign.refl 0⟩
  · have hb := (increasing_cell_positive_iff P a b hab hP).mp ⟨x,hx,hp⟩
    obtain ⟨y,hy,hyp⟩ := (increasing_cell_positive_iff Q c d hcd hQ).mpr (hbd.2.mp hb)
    exact ⟨y,hy,⟨by simp [ne_of_gt hp,ne_of_gt hyp],by simp [hp,hyp]⟩⟩

/-- Full three-sign behavior at positive infinity, including the zero polynomial. -/
theorem eventually_sign_leading (P : ℝ[X]) :
    ∀ᶠ x in Filter.atTop, SameSign (P.eval x) P.leadingCoeff := by
  filter_upwards [positive_infinity_signs P] with x hx
  exact ⟨hx.1.trans Polynomial.leadingCoeff_eq_zero.symm,hx.2⟩

theorem reflected_leading_signs (P Q : ℝ[X]) (hdegree : P.natDegree = Q.natDegree)
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff) :
    SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff := by
  rw [Polynomial.leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0),
    Polynomial.leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0)]
  simpa only [hdegree,mul_comm] using hlead.mul_left ((-X : ℝ[X]).leadingCoeff ^ Q.natDegree)

/-- A right ray is reduced to a proved bounded-cell transfer by taking actual
far-right endpoints whose signs are determined by the leading coefficients. -/
theorem increasing_right_cells_transfer (P Q : ℝ[X]) (a c : ℝ)
    (hP : ∀ x, a < x → 0 < P.derivative.eval x)
    (hQ : ∀ y, c < y → 0 < Q.derivative.eval y)
    (hac : SameSign (P.eval a) (Q.eval c))
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff) :
    ∀ x, a < x → ∃ y, c < y ∧ SameSign (P.eval x) (Q.eval y) := by
  intro x hx
  obtain ⟨b,hb,hxb⟩ := (Filter.Eventually.and (eventually_sign_leading P)
    (Filter.eventually_gt_atTop x)).exists
  obtain ⟨d,hd,hcd⟩ := (Filter.Eventually.and (eventually_sign_leading Q)
    (Filter.eventually_gt_atTop c)).exists
  have hbd := hb.trans (hlead.trans hd.symm)
  obtain ⟨y,hy,hs⟩ := increasing_cells_transfer P Q a b c d (hx.trans hxb) hcd
    (fun t ht => hP t ht.1) (fun t ht => hQ t ht.1) hac hbd x ⟨hx,hxb⟩
  exact ⟨y,hy.1,hs⟩

/-- Matching reflected leading coefficients supply the corresponding negative
infinity signs, completing the left-ray reconstruction. -/
theorem increasing_left_cells_transfer (P Q : ℝ[X]) (b d : ℝ)
    (hP : ∀ x, x < b → 0 < P.derivative.eval x)
    (hQ : ∀ y, y < d → 0 < Q.derivative.eval y)
    (hbd : SameSign (P.eval b) (Q.eval d))
    (hlead : SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff) :
    ∀ x, x < b → ∃ y, y < d ∧ SameSign (P.eval x) (Q.eval y) := by
  intro x hx
  obtain ⟨u,hu,hux⟩ := (Filter.Eventually.and (eventually_sign_leading (P.comp (-X)))
    (Filter.eventually_gt_atTop (-x))).exists
  obtain ⟨v,hv,hvd⟩ := (Filter.Eventually.and (eventually_sign_leading (Q.comp (-X)))
    (Filter.eventually_gt_atTop (-d))).exists
  have hac : SameSign (P.eval (-u)) (Q.eval (-v)) := by
    simpa only [eval_comp,eval_neg,eval_X] using hu.trans (hlead.trans hv.symm)
  obtain ⟨y,hy,hs⟩ := increasing_cells_transfer P Q (-u) b (-v) d
    (by linarith) (by linarith) (fun t ht => hP t ht.2) (fun t ht => hQ t ht.2)
    hac hbd x ⟨by linarith,hx⟩
  exact ⟨y,hy.2,hs⟩

/-- With no finite boundary cuts, both infinity signs produce a bounded window
and hence the whole-line higher-degree transfer. -/
theorem increasing_line_transfer (P Q : ℝ[X])
    (hP : ∀ x, 0 < P.derivative.eval x) (hQ : ∀ y, 0 < Q.derivative.eval y)
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff)
    (hreflect : SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff) :
    ∀ x, ∃ y, SameSign (P.eval x) (Q.eval y) := by
  intro x
  obtain ⟨u,hu,hux⟩ := (Filter.Eventually.and (eventually_sign_leading (P.comp (-X)))
    (Filter.eventually_gt_atTop (-x))).exists
  obtain ⟨v,hv⟩ := (eventually_sign_leading (Q.comp (-X))).exists
  have hac : SameSign (P.eval (-u)) (Q.eval (-v)) := by
    simpa only [eval_comp,eval_neg,eval_X] using hu.trans (hreflect.trans hv.symm)
  obtain ⟨y,_,hs⟩ := increasing_right_cells_transfer P Q (-u) (-v)
    (fun t _ => hP t) (fun t _ => hQ t) hac hlead x (by linarith)
  exact ⟨y,hs⟩

section Parameters

variable {R : Type*} [CommRing R]

/-- Agreement on the concrete finite projection family forces agreement of every
input coefficient, including coefficients exposed by parameter degree drops. -/
theorem projected_coeff_signs (qs : List R[X]) (f g : R →+* ℝ)
    (hproject : ∀ c ∈ projectionCoefficients qs, SameSign (f c) (g c))
    (P : R[X]) (hP : P ∈ qs) (k : ℕ) :
    SameSign (f (P.coeff k)) (g (P.coeff k)) := by
  by_cases hz : P.coeff k = 0
  · simpa only [hz,map_zero] using SameSign.refl 0
  · exact hproject _ (coeff_mem_projectionCoefficients qs P hP k hz)

/-- Equal finite projected signs force equal specialized supports, hence equal
actual degrees even when symbolic leading coefficients disappear. -/
theorem projected_support_eq (qs : List R[X]) (f g : R →+* ℝ)
    (hproject : ∀ c ∈ projectionCoefficients qs, SameSign (f c) (g c))
    (P : R[X]) (hP : P ∈ qs) : (P.map f).support = (P.map g).support := by
  ext k
  simp only [Polynomial.mem_support_iff,Polynomial.coeff_map]
  exact not_congr (projected_coeff_signs qs f g hproject P hP k).1

/-- Degree drops of a boundary polynomial are resolved inside the actual recursive
family before the pseudo-remainder identity is applied in either specialization. -/
theorem boundary_signs_transfer (P : R[X]) (qs : List R[X]) (f g : R →+* ℝ) (a b : ℝ)
    (hvalues : ∀ S ∈ lowerFamily P qs, SameSign (S.eval₂ f a) (S.eval₂ g b))
    (hleads : ∀ S ∈ lowerFamily P qs, SameSign (f S.leadingCoeff) (g S.leadingCoeff))
    (hroot : ∃ Q ∈ lowerFamily P qs, Q.map f ≠ 0 ∧ Q.eval₂ f a = 0) :
    SameSign (P.eval₂ f a) (P.eval₂ g b) := by
  obtain ⟨Q,hQ,hQne,hQa⟩ := hroot
  obtain ⟨S,hS,hmap,hSf⟩ := branchClosure_specialization P Q f hQne
  have hSm := lowerFamily_branchClosure P Q qs hQ S hS
  have hSa : S.eval₂ f a = 0 := by
    have h := congrArg (Polynomial.eval a) hmap
    simpa only [Polynomial.eval_map,hQa] using h
  have hSb : S.eval₂ g b = 0 := (hvalues S hSm).1.mp hSa
  have hSg : g S.leadingCoeff ≠ 0 := by
    intro hzero
    exact hSf ((hleads S hSm).1.mpr hzero)
  have hdeg : S.natDegree ≠ 0 := by
    intro hd
    have hc : S = C S.leadingCoeff := by
      simpa only [Polynomial.leadingCoeff,hd] using Polynomial.eq_C_of_natDegree_eq_zero hd
    have hv := congrArg (fun T : R[X] => T.eval₂ f a) hc
    have hzero : f S.leadingCoeff = 0 := by
      simpa only [Polynomial.eval₂_C,hSa] using hv.symm
    exact hSf hzero
  have hSne : S ≠ 0 := by intro h; simp [h] at hdeg
  have hrem := (lowerFamily_closed P qs S hSm hdeg).1
  have hf : SameSign (P.eval₂ f a) ((remainder P S).eval₂ f a) :=
    remainder_signs P S hSne f a hSa hSf
  have hg : SameSign (P.eval₂ g b) ((remainder P S).eval₂ g b) :=
    remainder_signs P S hSne g b hSb hSg
  exact hf.trans ((hvalues _ hrem).trans hg.symm)

end Parameters

end LinearStochastic.RealQECellComposition

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

open _root_.Set

noncomputable section

namespace LinearStochastic.RealQEGapIntervals

open Set Polynomial RealQEFiniteCells RealQECutTransport RealQECellComposition

/-- Optional nearest cuts. The specifications characterize every cut below or
above x, rather than assuming an unproved interval decomposition. -/
structure GapBounds (C : Finset ℝ) (x : ℝ) where
  /-- The greatest member of the finite set strictly below x, when one exists. -/
  left : Option C
  /-- The least member of the finite set strictly above x, when one exists. -/
  right : Option C
  left_spec : ∀ c : C, (c : ℝ) < x ↔ match left with
    | none => False
    | some a => c ≤ a
  right_spec : ∀ c : C, x < (c : ℝ) ↔ match right with
    | none => False
    | some b => b ≤ c

/-- The bounds are constructed from maxima/minima of finite subsets. -/
def gapBounds (C : Finset ℝ) (x : ℝ) : GapBounds C x := by
  classical
  let lo : Finset C := C.attach.filter (fun c : C => (c : ℝ) < x)
  let hi : Finset C := C.attach.filter (fun c : C => x < (c : ℝ))
  have hleft : ∃ a : Option C, ∀ c : C, (c : ℝ) < x ↔ match a with
      | none => False | some a => c ≤ a := by
    by_cases hlo : lo.Nonempty
    · refine ⟨some (lo.max' hlo),?_⟩
      intro c
      constructor
      · intro hc
        exact Finset.le_max' lo c (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hc⟩)
      · intro hc
        exact (show (c : ℝ) ≤ (lo.max' hlo : ℝ) from hc).trans_lt
          (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
    · refine ⟨none,?_⟩
      intro c
      constructor
      · intro hc
        exact hlo ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hc⟩⟩
      · exact False.elim
  have hright : ∃ b : Option C, ∀ c : C, x < (c : ℝ) ↔ match b with
      | none => False | some b => b ≤ c := by
    by_cases hhi : hi.Nonempty
    · refine ⟨some (hi.min' hhi),?_⟩
      intro c
      constructor
      · intro hc
        exact Finset.min'_le hi c (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hc⟩)
      · intro hc
        exact (Finset.mem_filter.mp (Finset.min'_mem hi hhi)).2.trans_le hc
    · refine ⟨none,?_⟩
      intro c
      constructor
      · intro hc
        exact hhi ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hc⟩⟩
      · exact False.elim
  exact ⟨Classical.choose hleft,Classical.choose hright,
    Classical.choose_spec hleft,Classical.choose_spec hright⟩

/-- The same nearest-cut description works in every corresponding target cut set. -/
theorem position_iff_bounds {C D : Finset ℝ} (e : C ≃o D) (x : ℝ) (hx : x ∉ C)
    (b : GapBounds C x) (y : ℝ) :
    Position e x y ↔
      (match b.left with | none => True | some a => (e a : ℝ) < y) ∧
      (match b.right with | none => True | some c => y < (e c : ℝ)) := by
  constructor
  · intro h
    constructor
    · cases hl : b.left with
      | none => trivial
      | some a => exact (h a).1.mp ((b.left_spec a).mpr (by simp only [hl]; exact le_rfl))
    · cases hr : b.right with
      | none => trivial
      | some c => exact (h c).2.mp ((b.right_spec c).mpr (by simp only [hr]; exact le_rfl))
  · rintro ⟨hl,hr⟩ c
    rcases lt_trichotomy (c : ℝ) x with hc | hc | hc
    · have hleft := (b.left_spec c).mp hc
      have htarget : (e c : ℝ) < y := by
        cases hla : b.left with
        | none => simp only [hla] at hleft
        | some a =>
          have hca : c ≤ a := by simpa only [hla] using hleft
          have hay : (e a : ℝ) < y := by simpa only [hla] using hl
          exact (show (e c : ℝ) ≤ (e a : ℝ) from e.monotone hca).trans_lt hay
      exact ⟨iff_of_true hc htarget,iff_of_false (not_lt_of_gt hc) (not_lt_of_gt htarget)⟩
    · exact False.elim (hx (hc ▸ c.2))
    · have hright := (b.right_spec c).mp hc
      have htarget : y < (e c : ℝ) := by
        cases hrb : b.right with
        | none => simp only [hrb] at hright
        | some a =>
          have hac : a ≤ c := by simpa only [hrb] using hright
          have hya : y < (e a : ℝ) := by simpa only [hrb] using hr
          exact hya.trans_le (e.monotone hac)
      exact ⟨iff_of_false (not_lt_of_gt hc) (not_lt_of_gt htarget),iff_of_true hc htarget⟩

/-- Complete increasing-cell transfer, stated directly in terms of ordered cuts.
The four bounded/unbounded cases are obtained from the constructed finite bounds. -/
theorem increasing_position_transfer {C D : Finset ℝ} (e : C ≃o D)
    (P Q : ℝ[X]) (x : ℝ) (hx : x ∉ C)
    (hP : ∀ z, Position (OrderIso.refl C) x z → 0 < P.derivative.eval z)
    (hQ : ∀ y, Position e x y → 0 < Q.derivative.eval y)
    (hpoints : ∀ c : C, SameSign (P.eval c) (Q.eval (e c)))
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff)
    (hreflect : SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff) :
    ∃ y, Position e x y ∧ SameSign (P.eval x) (Q.eval y) := by
  let b := gapBounds C x
  have hsource := position_iff_bounds (OrderIso.refl C) x hx b
  have htarget := position_iff_bounds e x hx b
  have hself : Position (OrderIso.refl C) x x := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  have hxb := (hsource x).mp hself
  cases hl : b.left with
  | none =>
    cases hr : b.right with
    | none =>
      obtain ⟨y,hy⟩ := increasing_line_transfer P Q
        (fun z => hP z ((hsource z).mpr (by simp [hl,hr])))
        (fun y => hQ y ((htarget y).mpr (by simp [hl,hr]))) hlead hreflect x
      exact ⟨y,(htarget y).mpr (by simp [hl,hr]),hy⟩
    | some c =>
      have hxc : x < (c : ℝ) := by simpa only [hl,hr,true_and,OrderIso.refl_apply] using hxb
      obtain ⟨y,hy,hs⟩ := increasing_left_cells_transfer P Q c (e c)
        (fun z hz => hP z ((hsource z).mpr (by
          simpa only [hl,hr,true_and,OrderIso.refl_apply] using hz)))
        (fun y hy => hQ y ((htarget y).mpr (by simpa only [hl,hr,true_and] using hy)))
        (hpoints c) hreflect x hxc
      exact ⟨y,(htarget y).mpr (by simpa only [hl,hr,true_and] using hy),hs⟩
  | some a =>
    cases hr : b.right with
    | none =>
      have hax : (a : ℝ) < x := by simpa only [hl,hr,and_true,OrderIso.refl_apply] using hxb
      obtain ⟨y,hy,hs⟩ := increasing_right_cells_transfer P Q a (e a)
        (fun z hz => hP z ((hsource z).mpr (by
          simpa only [hl,hr,and_true,OrderIso.refl_apply] using hz)))
        (fun y hy => hQ y ((htarget y).mpr (by simpa only [hl,hr,and_true] using hy)))
        (hpoints a) hlead x hax
      exact ⟨y,(htarget y).mpr (by simpa only [hl,hr,and_true] using hy),hs⟩
    | some c =>
      have haxc : (a : ℝ) < x ∧ x < (c : ℝ) := by
        simpa only [hl,hr,OrderIso.refl_apply] using hxb
      have hac : (a : ℝ) < c := haxc.1.trans haxc.2
      obtain ⟨y,hy,hs⟩ := increasing_cells_transfer P Q a c (e a) (e c) hac (e.strictMono hac)
        (fun z hz => hP z ((hsource z).mpr (by
          simpa only [hl,hr,OrderIso.refl_apply,Set.mem_Ioo] using hz)))
        (fun y hy => hQ y ((htarget y).mpr (by simpa only [hl,hr,Set.mem_Ioo] using hy)))
        (hpoints a) (hpoints c) x haxc
      exact ⟨y,(htarget y).mpr (by simpa only [hl,hr,Set.mem_Ioo] using hy),hs⟩

/-- Extra cuts do not destroy the constant-sign property of the true root cells. -/
theorem same_position_signs_of_roots_subset (C : Finset ℝ) (qs : List ℝ[X])
    (hcuts : rootCuts qs ⊆ C) {x y : ℝ} (h : Position (OrderIso.refl C) x y) :
    ∀ P ∈ qs, SameSign (P.eval x) (P.eval y) := by
  apply same_position_signs qs
  intro c
  exact h ⟨c,hcuts c.2⟩

theorem polynomial_position_transfer {C D : Finset ℝ} (e : C ≃o D) (P Q : ℝ[X])
    (hPderiv : P.derivative ≠ 0)
    (hPcuts : ∀ r ∈ P.derivative.roots.toFinset, r ∈ C)
    (hderiv : ∀ x y, Position e x y → SameSign (P.derivative.eval x) (Q.derivative.eval y))
    (hpoints : ∀ c : C, SameSign (P.eval c) (Q.eval (e c)))
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff)
    (hreflect : SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff) :
    ∀ x, ∃ y, Position e x y ∧ SameSign (P.eval x) (Q.eval y) := by
  intro x
  by_cases hx : x ∈ C
  · exact ⟨e ⟨x,hx⟩,Position.point e ⟨x,hx⟩,hpoints ⟨x,hx⟩⟩
  · have hne : P.derivative.eval x ≠ 0 := by
      intro hz
      apply hx
      apply hPcuts x
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPderiv).mpr hz)
    have hconst : ∀ z, Position (OrderIso.refl C) x z →
        SameSign (P.derivative.eval x) (P.derivative.eval z) := by
      intro z hz
      apply same_position_signs_of_roots_subset C [P.derivative] _ hz P.derivative (by simp)
      intro r hr
      apply hPcuts r
      simpa [rootCuts] using hr
    rcases lt_or_gt_of_ne hne with hn | hp
    · obtain ⟨y,hy,hs⟩ := increasing_position_transfer e (-P) (-Q) x hx
        (by intro z hz; simpa only [Polynomial.derivative_neg,Polynomial.eval_neg,neg_pos]
            using (hconst z hz).neg_iff.mp hn)
        (by intro y hy; simpa only [Polynomial.derivative_neg,Polynomial.eval_neg,neg_pos]
            using (hderiv x y hy).neg_iff.mp hn)
        (by intro c; simpa only [Polynomial.eval_neg] using (hpoints c).neg)
        (by simpa only [Polynomial.leadingCoeff_neg] using hlead.neg)
        (by simpa only [Polynomial.neg_comp,Polynomial.leadingCoeff_neg] using hreflect.neg)
      exact ⟨y,hy,by simpa only [Polynomial.eval_neg,neg_neg] using hs.neg⟩
    · exact increasing_position_transfer e P Q x hx
        (fun z hz => (hconst z hz).2.mp hp)
        (fun y hy => (hderiv x y hy).2.mp hp) hpoints hlead hreflect

end LinearStochastic.RealQEGapIntervals

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

open _root_.Set

noncomputable section

namespace LinearStochastic.RealQETableRefinement

open Polynomial Set RealQEFiniteCells RealQECutTransport RealQEGapIntervals

/-- A value/sign correspondence carries a source refined cut to a target refined cut. -/
theorem refined_cut_mem {C D : Finset ℝ} {e : C ≃o D} (P Q : ℝ[X])
    (hQ : Q ≠ 0) {x y : ℝ} (hx : x ∈ C ∪ P.roots.toFinset)
    (hpos : Position e x y) (hs : SameSign (P.eval x) (Q.eval y)) :
    y ∈ D ∪ Q.roots.toFinset := by
  classical
  rcases Finset.mem_union.mp hx with hx | hx
  · have hy := hpos.eq_of_eq_cut ⟨x,hx⟩ rfl
    exact Finset.mem_union_left _ (hy ▸ (e ⟨x,hx⟩).2)
  · apply Finset.mem_union_right
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ).mpr
    exact hs.1.mp (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hx)).2

/-- A correspondence of the enlarged cut sets preserving their positions relative to the old
cuts and the signs of P and Q at corresponding cuts. -/
structure RefinedCuts {C D : Finset ℝ} (e : C ≃o D) (P Q : ℝ[X]) where
  /-- The order isomorphism between the cut sets enlarged by the roots of P and Q, respectively. -/
  cuts : ↥(C ∪ P.roots.toFinset) ≃o ↥(D ∪ Q.roots.toFinset)
  positions : ∀ c : ↥(C ∪ P.roots.toFinset), Position e c (cuts c)
  signs : ∀ c : ↥(C ∪ P.roots.toFinset), SameSign (P.eval c) (Q.eval (cuts c))

/-- No root-order oracle is assumed: it is assembled from both local witness
directions and the actual derivative-root separation proved by Rolle. -/
def refinePolynomialCuts {C D : Finset ℝ} (e : C ≃o D) (P Q : ℝ[X])
    (hP : P.derivative ≠ 0) (hQ : Q.derivative ≠ 0)
    (hPC : ∀ r ∈ P.derivative.roots.toFinset, r ∈ C)
    (hQD : ∀ r ∈ Q.derivative.roots.toFinset, r ∈ D)
    (hforward : ∀ x, ∃ y, Position e x y ∧ SameSign (P.eval x) (Q.eval y))
    (hback : ∀ y, ∃ x, Position e x y ∧ SameSign (P.eval x) (Q.eval y)) :
    RefinedCuts e P Q := by
  have hPn : P ≠ 0 := by intro h; subst P; simp at hP
  have hQn : Q ≠ 0 := by intro h; subst Q; simp at hQ
  have hsepP := polynomial_roots_separated C P hP hPC
  have hsepQ := polynomial_roots_separated D Q hQ hQD
  have hfw : ∀ x ∈ C ∪ P.roots.toFinset, ∃ y ∈ D ∪ Q.roots.toFinset, Position e x y := by
    intro x hx
    obtain ⟨y,hy,hs⟩ := hforward x
    exact ⟨y,refined_cut_mem P Q hQn hx hy hs,hy⟩
  have hbw : ∀ y ∈ D ∪ Q.roots.toFinset, ∃ x ∈ C ∪ P.roots.toFinset, Position e x y := by
    intro y hy
    obtain ⟨x,hx,hs⟩ := hback y
    exact ⟨x,refined_cut_mem Q P hPn hy hx.symm hs.symm,hx⟩
  let e' := refineOrderIso e hsepP hsepQ hfw hbw
  have he' : ∀ c : ↥(C ∪ P.roots.toFinset), Position e c (e' c) :=
    refineOrderIso_position e hsepP hsepQ hfw hbw
  refine ⟨e',he',?_⟩
  intro c
  obtain ⟨y,hy,hs⟩ := hforward c
  have hym := refined_cut_mem P Q hQn c.2 hy hs
  have heq : (e' c : ℝ) = y := Position.unique_on_refinement hsepQ (e' c).2 hym (he' c) hy
  simpa only [heq] using hs

def polynomialRefinement {C D : Finset ℝ} (e : C ≃o D) (P Q : ℝ[X])
    (hP : P.derivative ≠ 0) (hQ : Q.derivative ≠ 0)
    (hPC : ∀ r ∈ P.derivative.roots.toFinset, r ∈ C)
    (hQD : ∀ r ∈ Q.derivative.roots.toFinset, r ∈ D)
    (hderiv : ∀ x y, Position e x y → SameSign (P.derivative.eval x) (Q.derivative.eval y))
    (hpoints : ∀ c : C, SameSign (P.eval c) (Q.eval (e c)))
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff)
    (hreflect : SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff) :
    RefinedCuts e P Q := by
  apply refinePolynomialCuts e P Q hP hQ hPC hQD
  · exact polynomial_position_transfer e P Q hP hPC hderiv hpoints hlead hreflect
  · intro y
    obtain ⟨x,hx,hs⟩ := polynomial_position_transfer e.symm Q P hQ hQD
      (fun u v h => (hderiv v u h.symm).symm)
      (by intro d; simpa only [e.apply_symm_apply] using (hpoints (e.symm d)).symm)
      hlead.symm hreflect.symm y
    exact ⟨x,hx.symm,hs.symm⟩

/-- Every old cut is fixed to its prescribed old correspondent. -/
theorem RefinedCuts.old_cut {C D : Finset ℝ} {e : C ≃o D} {P Q : ℝ[X]}
    (r : RefinedCuts e P Q) (c : C) :
    (r.cuts ⟨c,Finset.mem_union_left _ c.2⟩ : ℝ) = (e c : ℝ) :=
  (r.positions ⟨c,Finset.mem_union_left _ c.2⟩).eq_of_eq_cut c rfl

/-- A refined point/gap correspondence also preserves the old cut position. -/
theorem RefinedCuts.base_position {C D : Finset ℝ} {e : C ≃o D} {P Q : ℝ[X]}
    (r : RefinedCuts e P Q) {x y : ℝ} (h : Position r.cuts x y) : Position e x y := by
  intro c
  have hc := h ⟨c,Finset.mem_union_left _ c.2⟩
  simpa only [r.old_cut c] using hc

/-- The refined position classes are convex, including singleton root classes. -/
theorem position_ordConnected {C D : Finset ℝ} (e : C ≃o D) (x : ℝ) :
    {y | Position e x y}.OrdConnected := by
  apply Set.ordConnected_iff.mpr
  intro y hy z hz hyz t ht c
  constructor
  · exact ⟨fun hc => ((hy c).1.mp hc).trans_le ht.1,
      fun hc => (hz c).1.mpr (hc.trans_le ht.2)⟩
  · exact ⟨fun hc => ht.2.trans_lt ((hz c).2.mp hc),
      fun hc => (hy c).2.mpr (ht.1.trans_lt hc)⟩

/-- Root/zero equivalence on every refined position class follows from actual
root membership and the proved refined-cut signs. -/
theorem RefinedCuts.zero_iff {C D : Finset ℝ} {e : C ≃o D} {P Q : ℝ[X]}
    (r : RefinedCuts e P Q) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {x y : ℝ} (h : Position r.cuts x y) : P.eval x = 0 ↔ Q.eval y = 0 := by
  classical
  constructor
  · intro hx
    have hxc : x ∈ C ∪ P.roots.toFinset := Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hx))
    have hy := h.eq_of_eq_cut ⟨x,hxc⟩ rfl
    rw [hy]
    exact (r.signs ⟨x,hxc⟩).1.mp hx
  · intro hy
    have hyc : y ∈ D ∪ Q.roots.toFinset := Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hy))
    have hx := h.symm.eq_of_eq_cut ⟨y,hyc⟩ rfl
    rw [hx]
    apply (r.signs (r.cuts.symm ⟨y,hyc⟩)).1.mpr
    simpa only [r.cuts.apply_symm_apply] using hy

/-- Monotonicity on an entire position cell follows from its actual derivative sign. -/
theorem strictMonoOn_position {C D : Finset ℝ} (e : C ≃o D) (P : ℝ[X]) (x : ℝ)
    (hpos : ∀ z, Position e x z → 0 < P.derivative.eval z) :
    StrictMonoOn P.eval {z | Position e x z} := by
  apply strictMonoOn_of_deriv_pos (position_ordConnected e x).convex P.continuous.continuousOn
  intro z hz
  simpa only [Polynomial.deriv] using hpos z (interior_subset hz)

/-- The assembled refined cuts determine all the new point/gap signs. Root-free
old cells use IVT sign constancy; cells containing a new root use derivative
monotonicity and its transported order. -/
theorem RefinedCuts.signs_on_positions {C D : Finset ℝ} {e : C ≃o D} {P Q : ℝ[X]}
    (r : RefinedCuts e P Q) (hP : P.derivative ≠ 0) (hQ : Q.derivative ≠ 0)
    (hPC : ∀ z ∈ P.derivative.roots.toFinset, z ∈ C)
    (hderiv : ∀ x y, Position e x y → SameSign (P.derivative.eval x) (Q.derivative.eval y))
    (hforward : ∀ x, ∃ y, Position e x y ∧ SameSign (P.eval x) (Q.eval y))
    {x y : ℝ} (hxy : Position r.cuts x y) : SameSign (P.eval x) (Q.eval y) := by
  classical
  have hPn : P ≠ 0 := by intro h; subst P; simp at hP
  have hQn : Q ≠ 0 := by intro h; subst Q; simp at hQ
  have hbase := r.base_position hxy
  have hself : Position (OrderIso.refl C) x x := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  by_cases hxC : x ∈ C
  · let c : ↥(C ∪ P.roots.toFinset) := ⟨x,Finset.mem_union_left _ hxC⟩
    have hy := hxy.eq_of_eq_cut c rfl
    simpa only [hy] using r.signs c
  · have hdx : P.derivative.eval x ≠ 0 := by
      intro hz
      exact hxC (hPC x (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz)))
    have hconst : ∀ z, Position (OrderIso.refl C) x z →
        SameSign (P.derivative.eval x) (P.derivative.eval z) := by
      intro z hz
      apply same_position_signs_of_roots_subset C [P.derivative] _ hz P.derivative (by simp)
      intro a ha
      apply hPC a
      simpa [rootCuts] using ha
    by_cases hroot : ∃ z, Position e x z ∧ Q.eval z = 0
    · obtain ⟨z,hz,hQz⟩ := hroot
      have hzm : z ∈ D ∪ Q.roots.toFinset := Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQn).mpr hQz))
      let c := r.cuts.symm ⟨z,hzm⟩
      have hPz : P.eval (c : ℝ) = 0 := (r.signs c).1.mpr (by
        simpa only [c,r.cuts.apply_symm_apply] using hQz)
      have hcz : Position e c z := by
        simpa only [c,r.cuts.apply_symm_apply] using r.positions c
      have hsource : Position (OrderIso.refl C) x c := by
        intro d
        exact ⟨(hz d).1.trans (hcz d).1.symm,(hz d).2.trans (hcz d).2.symm⟩
      have horder : ((c : ℝ) < x ↔ z < y) := by
        simpa only [c,r.cuts.apply_symm_apply] using (hxy c).1
      have hzero := r.zero_iff hPn hQn hxy
      rcases lt_or_gt_of_ne hdx with hn | hp
      · have hmP := strictMonoOn_position (OrderIso.refl C) (-P) x (by
          intro a ha
          simpa only [derivative_neg,eval_neg,neg_pos] using (hconst a ha).neg_iff.mp hn)
        have hmQ := strictMonoOn_position e (-Q) x (by
          intro a ha
          simpa only [derivative_neg,eval_neg,neg_pos] using (hderiv x a ha).neg_iff.mp hn)
        have hleft : 0 < -P.eval x ↔ (c : ℝ) < x := by
          simpa only [Polynomial.eval_neg,hPz,neg_zero] using hmP.lt_iff_lt hsource hself
        have hright : 0 < -Q.eval y ↔ z < y := by
          simpa only [Polynomial.eval_neg,hQz,neg_zero] using hmQ.lt_iff_lt hz hbase
        have hneg : SameSign (-P.eval x) (-Q.eval y) :=
          ⟨by simpa only [neg_eq_zero] using hzero,hleft.trans (horder.trans hright.symm)⟩
        simpa only [neg_neg] using hneg.neg
      · have hmP := strictMonoOn_position (OrderIso.refl C) P x
          (fun a ha => (hconst a ha).2.mp hp)
        have hmQ := strictMonoOn_position e Q x (fun a ha => (hderiv x a ha).2.mp hp)
        have hleft : 0 < P.eval x ↔ (c : ℝ) < x := by
          simpa only [hPz] using hmP.lt_iff_lt hsource hself
        have hright : 0 < Q.eval y ↔ z < y := by
          simpa only [hQz] using hmQ.lt_iff_lt hz hbase
        exact ⟨hzero,hleft.trans (horder.trans hright.symm)⟩
    · obtain ⟨z,hz,hs⟩ := hforward x
      have hnon : ∀ a ∈ {a | Position e x a}, Q.eval a ≠ 0 := by
        intro a ha hzero
        exact hroot ⟨a,ha,hzero⟩
      exact hs.trans (sameSign_of_no_roots Q _ (position_ordConnected e x).isPreconnected hnon hz
          hbase)

/-- Add one higher-degree polynomial to an entire ordered family sign table.
All root order and point/gap signs are proved, then the actual root set is restored. -/
def addPolynomialTable (ps qs : List ℝ[X]) (t : SignTableEquivalence ps qs) (P Q : ℝ[X])
    (hP : P.derivative ≠ 0) (hQ : Q.derivative ≠ 0)
    (hPC : ∀ r ∈ P.derivative.roots.toFinset, r ∈ rootCuts ps)
    (hQD : ∀ r ∈ Q.derivative.roots.toFinset, r ∈ rootCuts qs)
    (hderiv : ∀ x y, Position t.cuts x y → SameSign (P.derivative.eval x) (Q.derivative.eval y))
    (hpoints : ∀ c : rootCuts ps, SameSign (P.eval c) (Q.eval (t.cuts c)))
    (hlead : SameSign P.leadingCoeff Q.leadingCoeff)
    (hreflect : SameSign (P.comp (-X)).leadingCoeff (Q.comp (-X)).leadingCoeff)
    (hzero : List.Forall₂ (fun S T => (S = 0 ↔ T = 0)) ps qs) :
    SignTableEquivalence (P :: ps) (Q :: qs) := by
  let r := polynomialRefinement t.cuts P Q hP hQ hPC hQD hderiv hpoints hlead hreflect
  have hforward := polynomial_position_transfer t.cuts P Q hP hPC hderiv hpoints hlead hreflect
  have hPn : P ≠ 0 := by intro h; subst P; simp at hP
  have hQn : Q ≠ 0 := by intro h; subst Q; simp at hQ
  apply pruneSignTable (P :: ps) (Q :: qs) (rootCuts ps ∪ P.roots.toFinset)
    (rootCuts qs ∪ Q.roots.toFinset) r.cuts
  · rw [rootCuts_cons,Finset.union_comm]
  · rw [rootCuts_cons,Finset.union_comm]
  · exact List.Forall₂.cons (iff_of_false hPn hQn) hzero
  · intro x y hxy
    exact List.Forall₂.cons (r.signs_on_positions hP hQ hPC hderiv hforward hxy)
      (t.signs x y (r.base_position hxy))

end LinearStochastic.RealQETableRefinement

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

noncomputable section

namespace LinearStochastic.RealQEProjectionCorrectness

open Polynomial RealQEFiniteCells RealQECutTransport RealQEGapIntervals

open RealQETableRefinement RealQERecursiveProjection RealQECellComposition RealQEProjection

variable {R : Type*} [CommRing R]

/-- An ordered root-cut and sign-table equivalence between the real polynomial families obtained
from coefficient maps f and g. -/
abbrev FamilyTable (qs : List R[X]) (f g : R →+* ℝ) :=
  SignTableEquivalence (qs.map (Polynomial.map f)) (qs.map (Polynomial.map g))

theorem family_signs {qs : List R[X]} {f g : R →+* ℝ} (t : FamilyTable qs f g)
    (x y : ℝ) (h : Position t.cuts x y) :
    ∀ P ∈ qs, SameSign ((P.map f).eval x) ((P.map g).eval y) := by
  simpa only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    using t.signs x y h

theorem projected_zero_iff (qs : List R[X]) (f g : R →+* ℝ)
    (hproject : ∀ c ∈ projectionCoefficients qs, SameSign (f c) (g c))
    (P : R[X]) (hP : P ∈ qs) : P.map f = 0 ↔ P.map g = 0 := by
  have hs := projected_support_eq qs f g hproject P hP
  rw [← Polynomial.support_eq_empty,← Polynomial.support_eq_empty,hs]

/-- A subfamily or a family represented by identical specializations inherits
an exact ordered table after auxiliary roots are pruned. -/
def representedTable (ps qs : List R[X]) (f g : R →+* ℝ) (t : FamilyTable qs f g)
    (hrep : ∀ P ∈ ps, ∃ Q ∈ qs, P.map f = Q.map f ∧ P.map g = Q.map g)
    (hzero : ∀ P ∈ ps, P.map f = 0 ↔ P.map g = 0) : FamilyTable ps f g := by
  have hcoverf : rootCuts (ps.map (Polynomial.map f)) ⊆ rootCuts (qs.map (Polynomial.map f)) := by
    intro x hx
    obtain ⟨S,hS,hne,hroot⟩ := (mem_rootCuts _ x).mp hx
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hS
    obtain ⟨Q,hQ,hf,_⟩ := hrep P hP
    apply (mem_rootCuts _ x).mpr
    refine ⟨Q.map f,List.mem_map.mpr ⟨Q,hQ,rfl⟩,?_,?_⟩
    · rwa [← hf]
    · rwa [← hf]
  have hcoverg : rootCuts (ps.map (Polynomial.map g)) ⊆ rootCuts (qs.map (Polynomial.map g)) := by
    intro x hx
    obtain ⟨S,hS,hne,hroot⟩ := (mem_rootCuts _ x).mp hx
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hS
    obtain ⟨Q,hQ,_,hg⟩ := hrep P hP
    apply (mem_rootCuts _ x).mpr
    refine ⟨Q.map g,List.mem_map.mpr ⟨Q,hQ,rfl⟩,?_,?_⟩
    · rwa [← hg]
    · rwa [← hg]
  apply pruneSignTable _ _ _ _ t.cuts hcoverf hcoverg
  · simpa only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same] using hzero
  · intro x y hxy
    simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    intro P hP
    obtain ⟨Q,hQ,hf,hg⟩ := hrep P hP
    rw [hf,hg]
    exact family_signs t x y hxy Q hQ

/-- Constant families have no real root cuts, including identically zero members. -/
theorem constant_family_roots_empty (qs : List R[X])
    (hconst : ∀ P ∈ qs, P.natDegree = 0) (f : R →+* ℝ) :
    rootCuts (qs.map (Polynomial.map f)) = ∅ := by
  classical
  induction qs with
  | nil => simp [rootCuts]
  | cons P qs ih =>
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (hconst P (by simp))
    rw [List.map_cons,rootCuts_cons,hc,Polynomial.map_C]
    simp only [Polynomial.roots_C,Multiset.toFinset_zero,Finset.empty_union]
    exact ih (fun Q hQ => hconst Q (List.mem_cons_of_mem _ hQ))

/-- Base case of the actual projection recursion. -/
def constantFamilyTable (qs : List R[X]) (hconst : ∀ P ∈ qs, P.natDegree = 0)
    (f g : R →+* ℝ)
    (hcoef : ∀ c ∈ qs.map (fun P => P.coeff 0), SameSign (f c) (g c)) : FamilyTable qs f g := by
  letI : IsEmpty (rootCuts (qs.map (Polynomial.map f))) :=
    Finset.isEmpty_coe_sort.mpr (constant_family_roots_empty qs hconst f)
  letI : IsEmpty (rootCuts (qs.map (Polynomial.map g))) :=
    Finset.isEmpty_coe_sort.mpr (constant_family_roots_empty qs hconst g)
  refine ⟨OrderIso.ofIsEmpty _ _,?_⟩
  intro x y _
  simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro P hP
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (hconst P hP)
  have hv := hcoef (P.coeff 0) (List.mem_map.mpr ⟨P,hP,rfl⟩)
  have hf := congrArg (fun T : R[X] => (T.map f).eval x) hc
  have hg := congrArg (fun T : R[X] => (T.map g).eval y) hc
  rw [Polynomial.map_C,Polynomial.eval_C] at hf hg
  rw [hf,hg]
  exact hv

/-- All
boundary signs come from the proved pseudo-remainder construction. -/
def nonzeroFamilyExtension (P : R[X]) (qs : List R[X]) (hp : P.natDegree ≠ 0)
    (f g : R →+* ℝ) (hf : f P.leadingCoeff ≠ 0) (hg : g P.leadingCoeff ≠ 0)
    (t : FamilyTable (lowerFamily P qs) f g)
    (hcoef : ∀ c ∈ projectionCoefficients (lowerFamily P qs), SameSign (f c) (g c))
    (hlead : SameSign (f P.leadingCoeff) (g P.leadingCoeff)) :
    FamilyTable (P :: lowerFamily P qs) f g := by
  have hnf := Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hf
  have hng := Polynomial.natDegree_map_of_leadingCoeff_ne_zero g hg
  have hPf : (P.map f).derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (hnf ▸ hp)
  have hPg : (P.map g).derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (hng ▸ hp)
  have hderivmem := derivative_mem_lowerFamily P qs
  have hCf : ∀ r ∈ (P.map f).derivative.roots.toFinset,
      r ∈ rootCuts ((lowerFamily P qs).map (Polynomial.map f)) := by
    intro r hr
    rw [Polynomial.derivative_map] at hr
    have hroot := Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hr)
    exact (mem_rootCuts _ r).mpr ⟨P.derivative.map f,List.mem_map.mpr ⟨_,hderivmem,rfl⟩,
      hroot.1,hroot.2⟩
  have hCg : ∀ r ∈ (P.map g).derivative.roots.toFinset,
      r ∈ rootCuts ((lowerFamily P qs).map (Polynomial.map g)) := by
    intro r hr
    rw [Polynomial.derivative_map] at hr
    have hroot := Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hr)
    exact (mem_rootCuts _ r).mpr ⟨P.derivative.map g,List.mem_map.mpr ⟨_,hderivmem,rfl⟩,
      hroot.1,hroot.2⟩
  have hderiv : ∀ x y, Position t.cuts x y →
      SameSign ((P.map f).derivative.eval x) ((P.map g).derivative.eval y) := by
    intro x y hxy
    simpa only [Polynomial.derivative_map] using family_signs t x y hxy P.derivative hderivmem
  have hpoints : ∀ c : rootCuts ((lowerFamily P qs).map (Polynomial.map f)),
      SameSign ((P.map f).eval c) ((P.map g).eval (t.cuts c)) := by
    intro c
    have hvalues := family_signs t c (t.cuts c) (Position.point t.cuts c)
    have hleads : ∀ S ∈ lowerFamily P qs, SameSign (f S.leadingCoeff) (g S.leadingCoeff) :=
      fun S hS => hcoef _ (leadingCoeff_mem_projectionCoefficients _ S hS)
    obtain ⟨S,hS,hSn,hSr⟩ := (mem_rootCuts _ (c : ℝ)).mp c.2
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hS
    have hb := boundary_signs_transfer P qs f g c (t.cuts c)
      (by simpa only [Polynomial.eval_map] using hvalues) hleads
      ⟨Q,hQ,hSn,by simpa only [Polynomial.eval_map] using hSr⟩
    simpa only [Polynomial.eval_map] using hb
  have hl : SameSign (P.map f).leadingCoeff (P.map g).leadingCoeff := by
    rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hf,
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero g hg]
  have hz : List.Forall₂ (fun S T => (S = 0 ↔ T = 0))
      ((lowerFamily P qs).map (Polynomial.map f)) ((lowerFamily P qs).map (Polynomial.map g)) := by
    simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact projected_zero_iff _ f g hcoef
  exact addPolynomialTable _ _ t (P.map f) (P.map g) hPf hPg hCf hCg hderiv hpoints hl
    (reflected_leading_signs _ _ (hnf.trans hng.symm) hl) hz

/-- The complete semantic correctness theorem for the terminating coefficient
projection: matching its finite polynomial signs gives an exact ordered table
of the whole input family, for arbitrary real specializations of the coefficient ring. -/
theorem projection_sign_table (qs : List R[X]) :
    ∀ (f g : R →+* ℝ),
      (∀ c ∈ projectionCoefficients qs, SameSign (f c) (g c)) →
      Nonempty (FamilyTable qs f g) := by
  classical
  apply projectionCoefficients_induction
    (fun qs cs => ∀ (f g : R →+* ℝ),
      (∀ c ∈ cs, SameSign (f c) (g c)) → Nonempty (FamilyTable qs f g))
  · intro rs hconst f g hcoef
    exact ⟨constantFamilyTable rs hconst f g hcoef⟩
  · intro rs hr ih f g hcoef
    let P := maxPolynomial rs hr
    let others := rs.erase P
    have hPspec := maxPolynomial_spec rs hr
    have hlow : ∀ c ∈ projectionCoefficients (lowerFamily P others), SameSign (f c) (g c) :=
      fun c hc => hcoef c (List.mem_cons_of_mem _ hc)
    obtain ⟨t⟩ := ih f g hlow
    change FamilyTable (lowerFamily P others) f g at t
    have hhead : SameSign (f P.leadingCoeff) (g P.leadingCoeff) := hcoef _ List.mem_cons_self
    have hwhole : ∀ c ∈ projectionCoefficients rs, SameSign (f c) (g c) := by
      rw [projectionCoefficients]
      simpa only [dite_eq_left hr] using hcoef
    have hzero := projected_zero_iff rs f g hwhole
    by_cases hf : f P.leadingCoeff = 0
    · have hg : g P.leadingCoeff = 0 := hhead.1.mp hf
      refine ⟨representedTable rs (lowerFamily P others) f g t ?_ hzero⟩
      intro S hS
      by_cases he : S = P
      · subst S
        exact ⟨P.eraseLead,eraseLead_mem_lowerFamily P others,
          (map_eraseLead_of_leading_zero P f hf).symm,
          (map_eraseLead_of_leading_zero P g hg).symm⟩
      · exact ⟨S,List.mem_append_left _ ((List.mem_erase_of_ne he).mpr hS),rfl,rfl⟩
    · have hg : g P.leadingCoeff ≠ 0 := by
        intro hg
        exact hf (hhead.1.mpr hg)
      let t' := nonzeroFamilyExtension P others hPspec.2.1 f g hf hg t hlow hhead
      refine ⟨representedTable rs (P :: lowerFamily P others) f g t' ?_ hzero⟩
      intro S hS
      refine ⟨S,?_,rfl,rfl⟩
      by_cases he : S = P
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((List.mem_erase_of_ne he).mpr hS))

/-- In particular every realized sign vector transfers. This consequence is
used by existential elimination; its proof retains the stronger ordered invariant. -/
theorem projection_sign_witness (qs : List R[X]) (f g : R →+* ℝ)
    (hcoef : ∀ c ∈ projectionCoefficients qs, SameSign (f c) (g c)) (x : ℝ) :
    ∃ y, ∀ P ∈ qs, SameSign (P.eval₂ f x) (P.eval₂ g y) := by
  obtain ⟨t⟩ := projection_sign_table qs f g hcoef
  obtain ⟨y,hy⟩ := exists_position t.cuts x
  refine ⟨y,?_⟩
  simpa only [Polynomial.eval_map] using family_signs t x y hy

end LinearStochastic.RealQEProjectionCorrectness

end

end

end Papers.arxiv_2610_14975

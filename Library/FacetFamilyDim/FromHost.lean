/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Forms
public import Library.FacetFamilyDim.Prism
public import Library.FacetFamilyDim.Hosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The host lemma for families in R^(D+2) gives the theorem on families of facets of dimension D.
The polytopes F_y have one table, so the facets, the faces, their ranks and the complete flags are the same for all y; take them from one F_(y0). The facet forms are regular (`reg_facetD`); the form of a face tau is the sum of the forms of the facets that contain tau. `real_fam` gives the truncated prism with one regular eps(y) for all y, so the forms H are regular. The corner u_g is the solution of the D + 2 equations H_(g m) = 0, s = 1, so it is regular (Cramer). The bottom vertices are (1, F_y(b), 0). `fam_of_realB` is the glueing.

Notes on the statements. For D = 3 the hypothesis holds (`famHost5`), so the two hypotheses can be met. No cited theorem.

=== STATEMENTS
* famFacet_of_host : For D >= 2 the host lemma for families `FamHostR (D + 2)` gives the end statement `FamFacet D` (`famFacet_of_host`). The host lemma is an explicit hypothesis here; the end file proves it for D >= 3.
-/

/-! # Facet family dim: from host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm PT4.Dm.Prm PT4.Fp PT4.GConv PT4.Mk

open PT4Fin (Eh hom)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4.Pa (iv iv_mul)

open PT4.Dm.Ct (Md Md_c Md_4)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv)

section

variable {σ : Type} {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ}

theorem em_reg {w : Basic E0 H0 → Eh D} {t : Basic E0 H0 → ℝ} (h1 : Reg E0 H0 fun y => (w y).1) (h2 : ∀ k, Reg E0 H0 fun y => (w y).2 k) (ht : Reg E0 H0 t) (a) : Reg E0 H0 fun y => Prm.em (w y) (t y) a := by
  refine Fin.cases h1 (fun a => ?_) a
  refine Fin.lastCases ?_ (fun k => ?_) a
  · simp only [Prm.em, Fin.cons_succ, Fin.snoc_last]; exact ht
  · simp only [Prm.em, Fin.cons_succ, Fin.snoc_castSucc]; exact h2 k

theorem nv_reg {f : Basic E0 H0 → Dual ℝ (Eh D)} (h : RegF E0 H0 f) {t : Basic E0 H0 → ℝ} (ht : Reg E0 H0 t) (a) : Reg E0 H0 fun y => nv (f y) (t y) a :=
  em_reg (h (fun _ => (1, 0)) Reg.one fun _ => Reg.zero) (fun k => h (fun _ => (0, Pi.single k 1)) Reg.zero fun j => by
    show Reg E0 H0 fun _ => (Pi.single k 1 : Fin D → ℝ) j
    simp only [Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]) ht a

variable {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

theorem pow_reg {f : Basic E0 H0 → ℝ} (h : Reg E0 H0 f) (k : ℕ) : Reg E0 H0 fun y => f y ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact Reg.one
  | succ k ih => simp only [pow_succ]; exact ih.mul h

/-- the corners are regular -/
theorem u_reg {H : Basic E0 H0 → N → EV (D + 2)} {ph s : Basic E0 H0 → EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)} (R : ∀ y, Rlz C (H y) (ph y) (s y) (u y) (f y))
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun y => s y a) (v : G) (a) : Reg E0 H0 fun y => u y v a := by
  have d := fun y => (R y).Md_det v one_ne_zero
  have e : ∀ y, Md C (H y) (s y) v 1 *ᵥ u y v = Pi.single (Fin.last (D + 1)) 1 := fun y => by
    funext i
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show (Md C (H y) (s y) v 1 *ᵥ u y v) (Fin.last (D + 1)) = _ from Md_4 v 1 (u y v), (R y).us]; simp
    · rw [Md_c, ((R y).un _ _).2.2 ⟨m, rfl⟩, mul_zero, Pi.single_eq_of_ne (show (m.castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) from (Fin.castSucc_lt_last m).ne)]
  have e2 : (fun y => u y v a) = fun y => iv (Md C (H y) (s y) v 1) a (Fin.last (D + 1)) := by
    funext y
    have : u y v = iv (Md C (H y) (s y) v 1) *ᵥ Pi.single (Fin.last (D + 1)) 1 := by rw [← e, Matrix.mulVec_mulVec, iv_mul (d y), Matrix.one_mulVec]
    rw [this, Matrix.mulVec, dotProduct_single, mul_one]
  rw [e2]
  exact Reg.iv (Md_reg Hr sr Reg.one (fun _ => one_pos) v) d _ _

end

/-- the bottom of the prism -/
def emL (D : ℕ) : Eh D →ₗ[ℝ] EV (D + 2) where
  toFun w := Prm.em w 0
  map_add' a b := pr_ext (by rw [pr_add, pr_em, pr_em, pr_em]) (by rw [tt_add, tt_em, tt_em, tt_em, add_zero])
  map_smul' c a := pr_ext (by rw [RingHom.id_apply, pr_smul, pr_em, pr_em]) (by rw [RingHom.id_apply, tt_smul, tt_em, tt_em, mul_zero])

/-- THE GLUEING HALF: the host lemma for families in R^(D+2) gives the end theorem for facets of dimension D -/
theorem famFacet_of_host {D : ℕ} (hD : 2 ≤ D) (DH : FamHostR (D + 2)) : FamFacet D := by
  classical
  intro s _ E H hne O _ F hF hc hr N
  let j0 : Basic E H := ⟨_, hne.some_mem⟩
  let x := hom (F j0)
  have h0 : Vf x ∅ := vf_empty _
  have h1 : ∀ i, Vf x {i} := fun i => (isFace_vf _ _).1 (PT4Fin.face_vertex _ (hF j0).2 i)
  have r4 : rk x Set.univ = D + 1 := rk_univ (hF j0)
  have hs : ∀ j Z, Vf x Z ↔ Vf (hom (F j)) Z := fun j Z => by
    have := hc j0 j Z
    rw [show (Equiv.refl O) '' Z = Z by simp, isFace_vf, isFace_vf] at this; exact this
  -- the facets and their regular forms
  let Fa : Type := {Z : Set O // Vf x Z ∧ rk x Z = D}
  have : Fintype Fa := Fintype.ofFinite _
  have ff : ∀ g : Fa, ∃ f : Basic E H → Dual ℝ (Eh D), RegF E H f ∧ ∀ y i, 0 ≤ f y (hom (F y) i) ∧ (f y (hom (F y) i) = 0 ↔ i ∈ g.1) := fun g =>
    reg_facetD (by omega) hF hr (fun y => (hs y _).1 g.2.1) fun y => (rk_eqB (hs y) h0 g.2.1).trans g.2.2
  choose n nr hn using ff
  have sp : ∀ (Z : Set O) (b : O), Vf x Z → b ∉ Z → ∃ g : Fa, Z ⊆ g.1 ∧ b ∉ g.1 := fun Z b hZ hb => by
    obtain ⟨g, g1, g2⟩ := fac_sep (F j0) Z hZ b hb
    exact ⟨⟨g.1, (isFace_vf _ _).1 g.2.1, rk_fac (hF j0) g⟩, g1, g2⟩
  -- the forms of the faces
  let al : Basic E H → Fcs x D → Dual ℝ (Eh D) := fun j τ => ∑ g : Fa, if τ.1 ⊆ g.1 then n g j else 0
  have ala : ∀ j τ y, al j τ y = ∑ g : Fa, if τ.1 ⊆ g.1 then n g j y else 0 := fun j τ y => by
    simp only [al, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl
  have alr : ∀ τ, RegF E H fun y => al y τ := fun τ w w1 w2 => by
    simp only [ala]
    refine Reg.sum _ fun g => ?_
    split_ifs; exacts [nr g w w1 w2, Reg.zero]
  have alt : ∀ (j : Basic E H) (τ : Fcs x D) (b : O), ∀ g ∈ (Finset.univ : Finset Fa), 0 ≤ if τ.1 ⊆ g.1 then n g j (hom (F j) b) else 0 := fun j τ b g _ => by split_ifs; exacts [(hn g j b).1, le_rfl]
  have M : ∀ j, Gm (Subtype.val : Fcs x D → Set O) (hom (F j)) (al j) := fun j => {
    one := fun b => rfl
    nn := fun τ b => by
      rw [ala]
      refine ⟨Finset.sum_nonneg (alt j τ b), ?_⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg (alt j τ b)]
      refine ⟨fun h => ?_, fun h g _ => ?_⟩
      · by_contra q
        obtain ⟨g, g1, g2⟩ := sp τ.1 b τ.2.1 q
        have := h g (Finset.mem_univ g)
        rw [if_pos g1] at this
        exact g2 ((hn g j b).2.1 this)
      · split_ifs with q
        exacts [(hn g j b).2.2 (q h), rfl]
    gen := fun y hy => fac_genB (hF j) fun Z hZ hr => by
      have vZ := (hs j Z).2 hZ
      have rZ : rk x Z = D := by rw [← rk_eqB (hs j) h0 vZ]; exact hr
      refine ⟨n ⟨Z, vZ, rZ⟩ j, hn ⟨Z, vZ, rZ⟩ j, ?_⟩
      have := hy ⟨Z, vZ, by omega, rZ.le⟩
      rw [ala, Finset.sum_eq_single (⟨Z, vZ, rZ⟩ : Fa) (fun g _ hg => if_neg fun q => hg (Subtype.ext (eq_of_rk vZ q (by rw [g.2.2, rZ])).symm)) (by simp)] at this
      rwa [if_pos (show Z ⊆ Z from le_rfl)] at this
    sp := fun Df h => hom_spB (hF j) Df h }
  have : Fintype (Flg x D) := Fintype.ofFinite _
  have : Fintype (Fcs x D) := Fintype.ofFinite _
  obtain ⟨L, Lf, Ln, C, c1, c2, c3⟩ := flag_comb r4 h0 h1 hD
  have : Fintype L := Fintype.ofFinite _
  have : Nonempty (Flg x D) := flag_ne r4 h0
  have P := flag_pos r4 h0 h1 hD
  obtain ⟨ε, εr, hε⟩ := real_fam M (fun τ b => alr τ _ (hom_reg hr b).1 (hom_reg hr b).2) P (by omega) C c1 c2 c3
  choose u hu using fun y => (hε y).2
  have Hr : ∀ m a, Reg E H fun y => Hf (fun τ : Fcs x D => rk x τ.1) (al y) (ε y) m a := by
    rintro (τ | o) a
    · refine nv_reg (alr τ) (Reg.neg ?_) a
      unfold ee
      split_ifs
      · exact pow_reg εr _
      · exact Reg.zero
    · exact nv_reg (f := fun _ => LinearMap.fst ℝ ℝ (Fin D → ℝ)) (fun _ h _ => h) (Reg.neg Reg.one) a
  have sg : ∀ i m : Fin (D + 2), Reg E H fun _ => (Pi.single i 1 : EV (D + 2)) m := fun i m => by
    simp only [Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  exact fam_of_realB hD DH hne (f := fun y b => Prm.em (hom (F y) b) 0) hu Hr (fun a => sg _ a) (fun a => sg _ a) (u_reg hu Hr fun a => sg _ a) (fun b a => em_reg (hom_reg hr b).1 (hom_reg hr b).2 Reg.zero a) F (fun _ => emL D)
    (fun _ a b h => by have := congrArg pr h; change pr (Prm.em a 0) = pr (Prm.em b 0) at this; rwa [pr_em, pr_em] at this) (fun j b => rfl) N fun _ _ => rfl

end PT4.Fdm

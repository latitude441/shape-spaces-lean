/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueNames
public import Library.FacetEveryDimension.Glue
public import Library.FacetEveryDimension.Real
public import Library.FacetFamilyDim.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The glueing with its own star at each corner and without a marked facet.
As in the sources. A form p with no corner on it is fixed by the vertices in B on it (`GeoJ.k0`), it is > 0 at all host vertices, and two such forms are different (`GeoJ.jn`); this is used in the place of p0.

Notes on the statements. The words `Pol`, `fct`, `Eqv`, `Cht` are the ones of the files. No cited theorem.

=== STATEMENTS
* HstJ : a host at each corner v, for the star with the names I v.
* glue_polJ : The vertices f_b and all host vertices, and the forms A_p and all hidden forms, are a double description.
* real_coreJ : EVERY realization is the image of one state J_j.
* glue_fullJ : The polytopes Q_j, one lattice, one state for each realization, the fields, and the linear map that carries the vertices of a realization to the vertices of J_j.
* fac_zero : The zeros of a facet of a host span its hyperplane, so there is one
* dist_coreJ : (5.5) different states are not equivalent
-/

/-! # Two polygons joint: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm

open PT4Fin PT4.Sm2

open PT4.Du (Dc Eqv Cht)

open PT4.Fdm (chartF chart0 ptsC)

section glue

variable {D : ℕ} {K : Type} {P G B : Type} {I : G → Type} [Fintype P] [Fintype G] [Fintype B] [∀ v, Fintype (I v)]

variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

/-- a host at each corner, without the lock -/
structure HstJ (A : K → P → (EV (D + 2))) (h : K → G → (EV (D + 2))) (r : ∀ v, I v → P) (x : ∀ v, K → U v → (EV (D + 2))) (s : ∀ v, K → S v → (EV (D + 2))) (Z : ∀ v, Option (I v) ⊕ S v → U v → Prop) : Prop where
  pol : ∀ v j, Pol (x v j) (fct (h j v) (fun i => A j (r v i)) (s v j))
  tab : ∀ v j g u, fct (h j v) (fun i => A j (r v i)) (s v j) g ⬝ᵥ x v j u = 0 ↔ Z v g u
  phi : ∀ v j y, h j v ⬝ᵥ y = 0 → (∀ i, 0 ≤ A j (r v i) ⬝ᵥ y) → ∀ σ, 0 ≤ s v j σ ⬝ᵥ y
  uni : ∀ v u u', Z v (.inl none) u → (∀ i, Z v (.inl (some i)) u → Z v (.inl (some i)) u') → u' = u

variable {A : K → P → (EV (D + 2))} {h : K → G → (EV (D + 2))} {f : K → B → (EV (D + 2))} {r : ∀ v, I v → P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → (EV (D + 2))} {s : ∀ v, K → S v → (EV (D + 2))} {Z : ∀ v, Option (I v) ⊕ S v → U v → Prop}

export PT4.Dm (XV)

export PT4.Dm (HF)

/-- the table of zeros -/
def Tb (r : ∀ v, I v → P) (Zf : P → B → Prop) (Z : ∀ v, Option (I v) ⊕ S v → U v → Prop) : P ⊕ (Σ v, S v) → B ⊕ (Σ v, U v) → Prop
  | .inl p, .inl b => Zf p b
  | .inl p, .inr q => ∃ i, r q.1 i = p ∧ Z q.1 (.inl (some i)) q.2
  | .inr _, .inl _ => False
  | .inr t, .inr q => ∃ u : U t.1, q = ⟨t.1, u⟩ ∧ Z t.1 (.inr t.2) u

/-- the name of a facet of the host at v (the first one has none) -/
def nmF (r : ∀ v, I v → P) (v : G) : Option (I v) ⊕ S v → Option (P ⊕ (Σ v, S v))
  | .inl none => none
  | .inl (some i) => some (.inl (r v i))
  | .inr σ => some (.inr ⟨v, σ⟩)

section

variable (HH : HstJ A h r x s Z)

include HH

theorem x_ne (v j u) : x v j u ≠ 0 := by
  obtain ⟨l, hl⟩ := (HH.pol v j).pos
  intro e; have := hl u; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this

theorem x_h (v j u) : h j v ⬝ᵥ x v j u ≤ 0 := by
  have : 0 ≤ (-h j v) ⬝ᵥ x v j u := (HH.pol v j).nn (.inl none) u
  rw [neg_dotProduct] at this; linarith

theorem x_r (v j u i) : 0 ≤ A j (r v i) ⬝ᵥ x v j u := (HH.pol v j).nn (.inl (some i)) u

/-- the zeros of a facet of a host span its hyperplane, so there is one -/
theorem fac_zero (v j g) : ∃ u, fct (h j v) (fun i => A j (r v i)) (s v j) g ⬝ᵥ x v j u = 0 := by
  by_contra hc
  push Not at hc
  have R := HH.pol v j
  have ex : ∀ y : (EV (D + 2)), ∃ c : ℝ, y = c • fct (h j v) (fun i => A j (r v i)) (s v j) g := fun y => R.kf g y fun u hu => absurd hu (hc u)
  obtain ⟨a, ha⟩ := ex (Pi.single 0 1)
  obtain ⟨b, hb⟩ := ex (Pi.single 1 1)
  have a0 := congrFun ha 0; have a1 := congrFun ha 1; have b0 := congrFun hb 0; have b1 := congrFun hb 1
  simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (show (1 : Fin (D + 2)) ≠ 0 by simp), Pi.single_eq_of_ne (show (0 : Fin (D + 2)) ≠ 1 by simp)] at a0 a1 b0 b1
  rcases mul_eq_zero.1 a1.symm with q | q
  · rw [q, zero_mul] at a0; exact one_ne_zero a0
  · rw [q, mul_zero] at b1; exact one_ne_zero b1

variable (GG : GeoJ A h f r Zf adj)

include GG

theorem x_far (v j u) : (∀ p, (∀ i, r v i ≠ p) → 0 < A j p ⬝ᵥ x v j u) ∧ ∀ v', v' ≠ v → 0 < h j v' ⬝ᵥ x v j u :=
  GG.far j v _ (x_ne HH v j u) (x_h HH v j u) (x_r HH v j u)

theorem x_A (v j u p) : 0 ≤ A j p ⬝ᵥ x v j u := by
  by_cases q : ∃ i, r v i = p
  · obtain ⟨i, rfl⟩ := q; exact x_r HH v j u i
  · push Not at q; exact ((x_far HH GG v j u).1 p q).le

omit GG in
theorem out (v j σ) {q : (EV (D + 2))} (h1 : ∀ p, 0 ≤ A j p ⬝ᵥ q) (h2 : 0 < h j v ⬝ᵥ q) : 0 < s v j σ ⬝ᵥ q :=
  hid (HH.pol v j) (HH.phi v j) σ h2 fun _ => h1 _

theorem HF_nn (j F V) : 0 ≤ HF A s j F ⬝ᵥ XV f x j V := by
  rcases F with p | ⟨v, σ⟩ <;> rcases V with b | ⟨v', u⟩
  · exact (GG.fn j p b).1
  · exact x_A HH GG v' j u p
  · exact (out HH v j σ (fun p => (GG.fn j p b).1) (GG.fh j v b)).le
  · by_cases e : v = v'
    · subst e; exact (HH.pol v j).nn (.inr σ) u
    · exact (out HH v j σ (fun p => x_A HH GG v' j u p) ((x_far HH GG v' j u).2 v e)).le

theorem HF_tab (j F V) : HF A s j F ⬝ᵥ XV f x j V = 0 ↔ Tb r Zf Z F V := by
  rcases F with p | ⟨v, σ⟩ <;> rcases V with b | ⟨v', u⟩
  · exact (GG.fn j p b).2
  · show A j p ⬝ᵥ x v' j u = 0 ↔ ∃ i, r v' i = p ∧ Z v' (.inl (some i)) u
    constructor
    · intro e
      by_contra hc
      push Not at hc
      by_cases q : ∃ i, r v' i = p
      · obtain ⟨i, rfl⟩ := q
        exact hc i rfl ((HH.tab v' j (.inl (some i)) u).1 e)
      · push Not at q; exact ((x_far HH GG v' j u).1 p q).ne' e
    · rintro ⟨i, rfl, hi⟩; exact (HH.tab v' j (.inl (some i)) u).2 hi
  · exact iff_of_false (out HH v j σ (fun p => (GG.fn j p b).1) (GG.fh j v b)).ne' id
  · show s v j σ ⬝ᵥ x v' j u = 0 ↔ ∃ u0 : U v, (⟨v', u⟩ : Σ v, U v) = ⟨v, u0⟩ ∧ Z v (.inr σ) u0
    by_cases e : v = v'
    · subst e
      constructor
      · intro q; exact ⟨u, rfl, (HH.tab v j (.inr σ) u).1 q⟩
      · rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact (HH.tab v j (.inr σ) u).2 hu
    · refine iff_of_false (out HH v j σ (fun p => x_A HH GG v' j u p) ((x_far HH GG v' j u).2 v e)).ne' ?_
      rintro ⟨u0, q, -⟩; exact e (congrArg Sigma.fst q).symm

end

section

variable (HH : HstJ A h r x s Z) (GG : GeoJ A h f r Zf adj)

include HH GG

/-- the double description of the glued polytope -/
theorem glue_polJ (j : K) : Pol (XV f x j) (HF A s j) := by
  classical
  obtain ⟨l, hl⟩ := GG.ln j
  obtain ⟨v1, -, -⟩ := GG.edge
  have fne : ∀ b, f j b ≠ 0 := fun b e => by have := GG.fh j v1 b; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have lp : ∀ V, 0 < l ⬝ᵥ XV f x j V := by
    rintro (b | ⟨v, u⟩)
    · exact hl _ (fne b) fun p => (GG.fn j p b).1
    · exact hl _ (x_ne HH v j u) fun p => x_A HH GG v j u p
  -- the forms at a corner
  have live : ∀ F : P ⊕ (Σ v, S v), (∃ p, F = .inl p ∧ ∀ v i, r v i ≠ p) ∨ ∃ v g, HF A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ some F = nmF r v g := by
    rintro (p | ⟨v, σ⟩)
    · by_cases q : ∀ v i, r v i ≠ p
      · exact .inl ⟨p, rfl, q⟩
      · push Not at q; obtain ⟨v, i, rfl⟩ := q; exact .inr ⟨v, .inl (some i), rfl, rfl⟩
    · exact .inr ⟨v, .inr σ, rfl, rfl⟩
  have off : ∀ (F : P ⊕ (Σ v, S v)) v u, HF A s j F ⬝ᵥ x v j u = 0 → ∃ g, HF A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ some F = nmF r v g := by
    rintro (p | ⟨v', σ⟩) v u e
    · obtain ⟨i, rfl, -⟩ := (HF_tab HH GG j (.inl p) (.inr ⟨v, u⟩)).1 e
      exact ⟨.inl (some i), rfl, rfl⟩
    · obtain ⟨u0, q, -⟩ := (HF_tab HH GG j (.inr ⟨v', σ⟩) (.inr ⟨v, u⟩)).1 e
      obtain rfl : v = v' := congrArg Sigma.fst q
      exact ⟨.inr σ, rfl, rfl⟩
  have nz : ∀ F, ∃ V, 0 < HF A s j F ⬝ᵥ XV f x j V := by
    intro F
    rcases live F with ⟨p, rfl, hp⟩ | ⟨v, g, e, -⟩
    · obtain ⟨u, -⟩ := (HH.pol v1 j).nz (.inl none)
      exact ⟨.inr ⟨v1, u⟩, (x_far HH GG v1 j u).1 p (hp v1)⟩
    · obtain ⟨u, hu⟩ := (HH.pol v j).nz g
      exact ⟨.inr ⟨v, u⟩, by rw [e]; exact hu⟩
  refine ⟨HF_nn HH GG j, ⟨l, lp⟩, nz, ?_, ?_, ?_, ?_, ?_⟩
  · -- kv
    rintro (b | ⟨v, u⟩) y hy
    · exact GG.fk j b y fun v i hz => hy (.inl (r v i)) ((GG.fn j _ b).2.2 hz)
    · by_cases e : h j v ⬝ᵥ x v j u = 0
      · refine top (HH.pol v j) e (fun u' hu' => ?_) (fun i q => hy (.inl (r v i)) q) fun σ q => hy (.inr ⟨v, σ⟩) q
        refine HH.uni v u u' ((HH.tab v j (.inl none) u).1 (by show (-h j v) ⬝ᵥ _ = 0; rw [neg_dotProduct, e, neg_zero])) fun i hi => ?_
        exact (HH.tab v j (.inl (some i)) u').1 (hu' i ((HH.tab v j (.inl (some i)) u).2 hi))
      · refine (HH.pol v j).kv u y ?_
        rintro ((_ | i) | σ) q
        · exfalso
          have q' : (-h j v) ⬝ᵥ x v j u = 0 := q
          rw [neg_dotProduct] at q'; exact e (by linarith)
        · exact hy (.inl (r v i)) q
        · exact hy (.inr ⟨v, σ⟩) q
  · -- kf
    intro F y hy
    rcases live F with ⟨p, rfl, hp⟩ | ⟨v, g, e, -⟩
    · exact GG.k0 j p hp y fun b hb => hy (.inl b) ((GG.fn j p b).2.2 hb)
    · rw [e]
      exact (HH.pol v j).kf g y fun u hu => hy (.inr ⟨v, u⟩) (by rw [e]; exact hu)
  · -- iv
    intro V V' c hc
    have cp : 0 < c := by
      have := lp V'
      rw [hc, dotProduct_smul, smul_eq_mul] at this
      exact pos_of_mul_pos_left this (lp V).le
    rcases V with b | ⟨v, u⟩ <;> rcases V' with b' | ⟨v', u'⟩
    · refine congrArg _ (GG.fi b b' fun p hp => (GG.fn j p b').2.1 ?_)
      have hc' : f j b' = c • f j b := hc
      rw [hc', dotProduct_smul, (GG.fn j p b).2.2 hp, smul_zero]
    · exfalso
      have hc' : x v' j u' = c • f j b := hc
      have h1 := x_h HH v' j u'
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_pos cp (GG.fh j v' b); linarith
    · exfalso
      have hc' : f j b' = c • x v j u := hc
      have h1 := GG.fh j v b'
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
    · have hc' : x v' j u' = c • x v j u := hc
      by_cases e : v = v'
      · subst e; rw [(HH.pol v j).iv u u' c hc']
      · exfalso
        have h1 := (x_far HH GG v' j u').2 v e
        rw [hc', dotProduct_smul, smul_eq_mul] at h1
        have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
  · -- jf
    intro F F' c hc
    rcases live F with ⟨p, rfl, hp⟩ | ⟨v, g, e, e'⟩
    · rcases live F' with ⟨p', rfl, hp'⟩ | ⟨v, g, e, e'⟩
      · exact congrArg _ (GG.jn j p p' c hp hp' hc)
      · exfalso
        obtain ⟨u, hu⟩ := fac_zero HH v j g
        rw [← e, hc, smul_dotProduct, smul_eq_mul] at hu
        have h1 : 0 < HF A s j (.inl p) ⬝ᵥ x v j u := (x_far HH GG v j u).1 p (hp v)
        have c0 := (mul_eq_zero.1 hu).resolve_right h1.ne'
        obtain ⟨V, hV⟩ := nz F'
        rw [hc, c0, zero_smul, zero_dotProduct] at hV; exact lt_irrefl _ hV
    · obtain ⟨u, hu⟩ := fac_zero HH v j g
      obtain ⟨g', e1, e2⟩ := off F' v u (by rw [hc, smul_dotProduct, e, hu, smul_zero])
      have := (HH.pol v j).jf g g' c (by rw [← e1, hc, e])
      exact Option.some.inj (by rw [e2, e', this])
  · -- comp
    intro y hy
    by_cases hv : ∀ v, 0 ≤ h j v ⬝ᵥ y
    · obtain ⟨c, z, c0, hz, e⟩ := GG.k1 j y (fun p => hy (.inl p)) hv
      choose d d0 hd using fun v => (HH.pol v j).comp (z v) (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ z v; rw [neg_dotProduct, (hz v).1, neg_zero]
        · exact (hz v).2 i
        · exact HH.phi v j _ (hz v).1 (hz v).2 σ)
      refine ⟨Sum.elim c fun q => d q.1 q.2, ?_, ?_⟩
      · rintro (b | ⟨v, u⟩); exacts [c0 b, d0 v u]
      · rw [Fintype.sum_sum_type, Fintype.sum_sigma, e]
        congr 1
        exact Finset.sum_congr rfl fun v _ => hd v
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      obtain ⟨d, d0, hd⟩ := (HH.pol v j).comp y (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ y; rw [neg_dotProduct]; linarith
        · exact hy (.inl (r v i))
        · exact hy (.inr ⟨v, σ⟩))
      refine ⟨Sum.elim (fun _ => 0) fun q => if e : q.1 = v then d (e ▸ q.2) else 0, ?_, ?_⟩
      · rintro (b | ⟨v', u⟩)
        · exact le_rfl
        · simp only [Sum.elim_inr]; split_ifs with e
          exacts [d0 _, le_rfl]
      · rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_single v]
        · simp only [Sum.elim_inl, zero_smul, Finset.sum_const_zero, zero_add, Sum.elim_inr, dite_true]
          exact hd
        · intro v' _ hne
          refine Finset.sum_eq_zero fun u _ => ?_
          simp only [Sum.elim_inr, dite_eq_right hne, zero_smul]
        · intro q; exact absurd (Finset.mem_univ v) q

end

section

variable (HH : HstJ A h r x s Z) (GG : GeoJ A h f r Zf adj)

include HH GG

/-- (5.5) different states are not equivalent -/
theorem dist_coreJ {j j' : K} (e : Eqv (XV f x j) (XV f x j')) : j = j' := by
  obtain ⟨Θ, c, hc⟩ := e
  obtain ⟨v, v', e⟩ := GG.edge
  refine (GG.frame v v' e j j' Θ fun i _ _ => ?_).1
  exact second1 (HH.pol v j) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v j (.inl (some i)) u) (i := i) (Ψ := Θ) (c := fun u => c (.inr ⟨v, u⟩)) (y := fun u => x v j' u) (fun u => hc (.inr ⟨v, u⟩)) fun u =>
    ⟨(HH.pol v j').nn (.inl (some i)) u, HH.tab v j' (.inl (some i)) u⟩

/-- EVERY REALIZATION is an image of one J_j, and the state j is over each field that holds the coordinates -/
theorem real_coreJ {ov : K → Subfield ℝ → Prop} (LK : ∀ v (y : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), (∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)) ∧ ∀ L : Subfield ℝ, (∀ u a, y u a ∈ L) → ov j L) (y : B ⊕ (Σ v, U v) → EV (D + 2)) (t : P ⊕ (Σ v, S v) → EV (D + 2)) (H : ∀ F V, 0 ≤ t F ⬝ᵥ y V ∧ (t F ⬝ᵥ y V = 0 ↔ Tb r Zf Z F V)) : ∃ j, Eqv (XV f x j) y ∧ ∀ L : Subfield ℝ, (∀ V a, y V a ∈ L) → ov j L := by
  classical
  have T2 : ∀ v (σ : S v) (u : U v), Tb r Zf Z (.inr ⟨v, σ⟩) (.inr ⟨v, u⟩) ↔ Z v (.inr σ) u := fun v σ u =>
    ⟨by rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact hu, fun hu => ⟨u, rfl, hu⟩⟩
  choose J Ψ c hc hL using fun v => LK v (fun u => y (.inr ⟨v, u⟩)) (fun σ => t (.inr ⟨v, σ⟩)) fun σ u => ⟨(H _ _).1, (H _ _).2.trans (T2 v σ u)⟩
  have T1 : ∀ v (i : I v) (u : U v), Tb r Zf Z (.inl (r v i)) (.inr ⟨v, u⟩) ↔ Z v (.inl (some i)) u := fun v i u =>
    (HF_tab HH GG (J v) (.inl (r v i)) (.inr ⟨v, u⟩)).symm.trans (HH.tab v (J v) (.inl (some i)) u)
  have sec : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, t (.inl (r v i)) ⬝ᵥ Ψ v z = a * (A (J v) (r v i) ⬝ᵥ z) := fun v i =>
    second1 (HH.pol v (J v)) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v (J v) (.inl (some i)) u) (hc v) fun u => ⟨(H _ _).1, (H _ _).2.trans (T1 v i u)⟩
  -- one state, one frame
  have step : ∀ v v', adj v v' → J v = J v' ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v z = a • Ψ v' z := by
    intro v v' e
    obtain ⟨e1, a, a0, ha⟩ := GG.frame v v' e (J v) (J v') ((Ψ v).trans (Ψ v').symm) (by
      intro i i' q
      obtain ⟨a, a0, ha⟩ := sec v i
      obtain ⟨b, b0, hb⟩ := sec v' i'
      refine ⟨a / b, div_pos a0 b0, fun z => ?_⟩
      have h1 := hb ((Ψ v').symm (Ψ v z))
      rw [LinearEquiv.apply_symm_apply, ← q, ha] at h1
      show A (J v') (r v i) ⬝ᵥ (Ψ v').symm (Ψ v z) = _
      rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ b0.ne'])
    refine ⟨e1, a, a0, fun z => ?_⟩
    have h1 : (Ψ v').symm (Ψ v z) = a • z := ha z
    rw [LinearEquiv.symm_apply_eq] at h1
    rw [h1, map_smul]
  obtain ⟨v0, -, -⟩ := GG.edge
  have all : ∀ v, J v0 = J v ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v0 z = a • Ψ v z := by
    intro v
    induction GG.con v0 v with
    | refl => exact ⟨rfl, 1, one_pos, fun z => (one_smul _ _).symm⟩
    | tail _ e ih =>
      obtain ⟨e1, a, a0, ha⟩ := ih
      obtain ⟨e2, b, b0, hb⟩ := step _ _ e
      exact ⟨e1.trans e2, a * b, mul_pos a0 b0, fun z => by rw [ha, hb, smul_smul]⟩
  have sec' : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, t (.inl (r v i)) ⬝ᵥ Ψ v0 z = a * (A (J v0) (r v i) ⬝ᵥ z) := by
    intro v i
    obtain ⟨e1, a, a0, ha⟩ := all v
    obtain ⟨b, b0, hb⟩ := sec v i
    exact ⟨a * b, mul_pos a0 b0, fun z => by rw [ha, dotProduct_smul, smul_eq_mul, hb, e1, mul_assoc]⟩
  have hb : ∀ b, ∃ a : ℝ, 0 < a ∧ y (.inl b) = a • Ψ v0 (f (J v0) b) := by
    intro b
    set z := (Ψ v0).symm (y (.inl b)) with hz
    have yz : y (.inl b) = Ψ v0 z := by rw [hz, LinearEquiv.apply_symm_apply]
    obtain ⟨a, ha⟩ := GG.fk (J v0) b z fun v i q => by
      obtain ⟨m, m0, hm⟩ := sec' v i
      have h1 := (H (.inl (r v i)) (.inl b)).2.2 q
      rw [yz, hm] at h1
      exact (mul_eq_zero.1 h1).resolve_left m0.ne'
    refine ⟨a, ?_, by rw [yz, ha, map_smul]⟩
    obtain ⟨v, i, q⟩ := GG.f0 b
    obtain ⟨m, m0, hm⟩ := sec' v i
    have h1 : 0 < t (.inl (r v i)) ⬝ᵥ y (.inl b) := lt_of_le_of_ne (H _ _).1 fun e => q ((H (.inl (r v i)) (.inl b)).2.1 e.symm)
    rw [yz, hm, ha, dotProduct_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_left (pos_of_mul_pos_right h1 m0.le) (GG.fn _ _ _).1
  choose d d0 hd using hb
  choose e1 a a0 ha using all
  refine ⟨J v0, ⟨Ψ v0, Sum.elim d fun q => (a q.1)⁻¹ * c q.1 q.2, ?_⟩, fun L hy => hL v0 L fun u a => hy _ a⟩
  rintro (b | ⟨v, u⟩)
  · exact ⟨d0 b, hd b⟩
  · refine ⟨mul_pos (inv_pos.2 (a0 v)) (hc v u).1, ?_⟩
    show y (.inr ⟨v, u⟩) = ((a v)⁻¹ * c v u) • Ψ v0 (x v (J v0) u)
    rw [(hc v u).2, ha, smul_smul, e1 v]
    congr 1
    field_simp [(a0 v).ne']

/-- THE GLUEING THEOREM WITH FIELDS AND WITH THE FORMULA OF THE VERTICES -/
theorem glue_fullJ [Nonempty K] {ov : K → Subfield ℝ → Prop} (LK : ∀ v (y : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), (∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)) ∧ ∀ L : Subfield ℝ, (∀ u a, y u a ∈ L) → ov j L)
    {l : EV (D + 2)} (hl : ∀ j y, y ≠ 0 → (∀ p, 0 ≤ A j p ⬝ᵥ y) → 0 < l ⬝ᵥ y) (lL : ∀ j L, ov j L → ∀ a, l a ∈ L) (fL : ∀ j L, ov j L → ∀ b a, f j b a ∈ L)
    (xL : ∀ j L, ov j L → ∀ v u, ∃ c : ℝ, 0 < c ∧ ∀ a, c * x v j u a ∈ L)
    {N : ℕ}
    (hN : ∃ v, N < Fintype.card B + Fintype.card (U v)) :
    ∃ (Q : K → (B ⊕ (Σ v, U v)) → Fin (D + 1) → ℝ) (i0 : Fin (D + 2)) (T1 : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)), N < Fintype.card (B ⊕ (Σ v, U v)) ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl _)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl _) ↔ y = y') ∧
      (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
      (∀ (y) (g : EV (D + 2)), (∀ V, 0 ≤ g ⬝ᵥ XV f x y V) → PU6.IsFace (Q y) {V | g ⬝ᵥ XV f x y V = 0}) ∧
      (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ov y L) ∧
      (∀ j V k, Q j V k = (l ⬝ᵥ XV f x j V)⁻¹ * XV f x j V (i0.succAbove k)) ∧
      ∀ j (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsProjIso (Q j) w σ ↔ Eqv (XV f x j) (fun V => T1 (hom (w ∘ σ) V)) := by
  classical
  have p := glue_polJ HH GG
  let j0 : K := Classical.arbitrary K
  obtain ⟨v1, -, -⟩ := GG.edge
  have fne : ∀ j b, f j b ≠ 0 := fun j b e => by have := GG.fh j v1 b; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have lp : ∀ j V, 0 < l ⬝ᵥ XV f x j V := fun j V => by
    refine hl j _ ?_ fun q => (p j).nn (.inl q) V
    rintro e0
    rcases V with b | q
    · exact fne j b e0
    · obtain ⟨m, hm⟩ := (HH.pol q.1 j).pos
      have := hm q.2; rw [show x q.1 j q.2 = 0 from e0, dotProduct_zero] at this; exact lt_irrefl _ this
  have l0 : l ≠ 0 := by
    rintro rfl
    have no : ∀ i : B ⊕ (Σ v, U v), False := fun i => by have := lp j0 i; rw [zero_dotProduct] at this; exact lt_irrefl _ this
    obtain ⟨v, hv⟩ := hN
    have e1 : Fintype.card B = 0 := Fintype.card_eq_zero_iff.2 ⟨fun b => no (.inl b)⟩
    have e2 : Fintype.card (U v) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun u => no (.inr ⟨v, u⟩)⟩
    omega
  obtain ⟨T0, i00, hT0⟩ := chartF l l0
  choose Q c hT' hQv using fun j => ptsC hT0 (lp j)
  have pd := fun j => (p j).dc
  have CC : ∀ j, Cht (XV f x j) (Q j) := fun j => ⟨T0, c j, hT' j⟩
  have hQ : ∀ j, PU6.IsPolytope (Q j) := fun j => (pd j).poly (CC j)
  have c0 : ∀ j i, 0 < c j i := fun j i => (hT' j i).1
  let T : K → Eh (D + 1) ≃ₗ[ℝ] EV (D + 2) := fun _ => T0
  let i0 : K → Fin (D + 2) := fun _ => i00
  have hT : ∀ j i, T j (hom (Q j) i) = c j i • XV f x j i := fun j i => (hT' j i).2
  obtain ⟨T1, hT1⟩ := chart0 (D + 1)
  have rf : ∀ {ι : Type} (Z : Set ι), (Equiv.refl ι) '' Z = Z := fun Z => by simp
  have fs : ∀ j j' Z, PU6.IsFace (Q j) Z → PU6.IsFace (Q j') Z := fun j j' Z q => ((CC j').face Z).2
    ((pd j).same (pd j') (fun g V => (HF_tab HH GG j' g V).trans (HF_tab HH GG j g V).symm) Z (((CC j).face Z).1 q))
  -- names of a realization
  have br : ∀ j (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsProjIso (Q j) w σ ↔ Eqv (XV f x j) (fun V => T1 (hom (w ∘ σ) V)) := fun j κ w σ =>
    (CC j).proj (show Cht (fun V => T1 (hom (w ∘ σ) V)) (w ∘ σ) from ⟨T1, fun _ => 1, fun V => ⟨one_pos, (one_smul ℝ _).symm⟩⟩)
  have eqt : ∀ {a b d : B ⊕ (Σ v, U v) → EV (D + 2)}, Eqv a d → Eqv b d → Eqv a b := by
    rintro a b d ⟨g, m, hm⟩ ⟨g', m', hm'⟩
    refine ⟨g.trans g'.symm, fun V => (m' V)⁻¹ * m V, fun V => ⟨mul_pos (inv_pos.2 (hm' V).1) (hm V).1, ?_⟩⟩
    have h1 : g' (b V) = (m' V)⁻¹ • d V := by rw [(hm' V).2, smul_smul, inv_mul_cancel₀ (hm' V).1.ne', one_smul]
    show b V = _ • g'.symm (g (a V))
    rw [← map_smul, LinearEquiv.eq_symm_apply, h1, (hm V).2, smul_smul]
  have uq : ∀ j j' (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsProjIso (Q j) w σ → PU6.IsProjIso (Q j') w σ → j = j' := fun j j' κ w σ a b =>
    dist_coreJ HH GG (eqt ((br j κ w σ).1 a) ((br j' κ w σ).1 b))
  refine ⟨Q, i00, T1, ?_, hQ, fun j j' Z => by rw [rf]; exact ⟨fs j j' Z, fs j' j Z⟩, ?_, ?_, ?_, ?_, hQv, br⟩
  · obtain ⟨v, hv⟩ := hN
    refine lt_of_lt_of_le hv ?_
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left (Fintype.card_le_of_injective (fun u => (⟨v, u⟩ : Σ v, U v)) fun u u' e => by simpa using e) _
  · intro j j'
    constructor
    · intro e
      refine uq j j' _ (Q j') (Equiv.refl _) e ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩
    · rintro rfl; exact ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩
  · intro j κ _ w σ hσ
    have par : ∀ g, ∃ t : EV (D + 2), ∀ V, 0 ≤ t ⬝ᵥ T1 (hom (w ∘ σ) V) ∧ (t ⬝ᵥ T1 (hom (w ∘ σ) V) = 0 ↔ Tb r Zf Z g V) := by
      intro g
      obtain ⟨φ, h1, h2⟩ := (face_iff w _).1 ((hσ _).1 (((CC j).face {V | HF A s j g ⬝ᵥ XV f x j V = 0}).2 ⟨HF A s j g, (p j).nn g, rfl⟩))
      obtain ⟨z, hz⟩ := PT4.Du.rep' T1 φ
      refine ⟨z, fun V => ⟨by rw [← hz]; exact h1 (σ V), ?_⟩⟩
      rw [← hz, ← HF_tab HH GG j]
      have := Set.ext_iff.1 h2 (σ V)
      rw [σ.injective.mem_set_image] at this
      exact this.symm
    choose t ht using par
    obtain ⟨j', hj', -⟩ := real_coreJ HH GG LK _ t ht
    have e := (br j' κ w σ).2 hj'
    exact ⟨j', e, fun j'' e' => uq _ _ κ w σ e' e⟩
  · exact fun j g hg => ((CC j).face _).2 ⟨g, hg, rfl⟩
  · intro j L
    constructor
    · rintro ⟨κ, _, w, σ, -, hσ, wL⟩
      obtain ⟨g, k, hk⟩ := (br j κ w σ).1 hσ
      obtain ⟨g', hg'⟩ := PT4.Du.adj g.symm
      have val : ∀ F V, g' (HF A s j F) ⬝ᵥ T1 (hom (w ∘ σ) V) = k V * (HF A s j F ⬝ᵥ XV f x j V) := fun F V => by
        have e2 : T1 (hom (w ∘ σ) V) = k V • g (XV f x j V) := (hk V).2
        rw [hg', e2, map_smul, LinearEquiv.symm_apply_apply, dotProduct_smul, smul_eq_mul]
      obtain ⟨j', h1, h2⟩ := real_coreJ HH GG LK (fun V => T1 (hom (w ∘ σ) V)) (fun F => g' (HF A s j F)) fun F V => by
        rw [val, ← HF_tab HH GG j]
        exact ⟨mul_nonneg (hk V).1.le ((p j).nn F V), by rw [mul_eq_zero, or_iff_right (hk V).1.ne']⟩
      obtain rfl : j = j' := uq j j' κ w σ hσ ((br j' κ w σ).2 h1)
      refine h2 L fun V a => ?_
      rcases hT1 (w (σ V)) a with h | ⟨m, h⟩
      · show T1 (1, w (σ V)) a ∈ L; rw [h]; exact one_mem _
      · show T1 (1, w (σ V)) a ∈ L; rw [h]; exact wL _ _
    · intro ho
      refine ⟨_, inferInstance, Q j, Equiv.refl _, hQ j, ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩, fun V a => ?_⟩
      have key : ∀ (b : ℝ) (z : EV (D + 2)), b ≠ 0 → (∀ a, b * z a ∈ L) → (l ⬝ᵥ z)⁻¹ * z ((i0 j).succAbove a) ∈ L := fun b z b0 hz => by
        have : (l ⬝ᵥ z)⁻¹ * z ((i0 j).succAbove a) = (l ⬝ᵥ (b • z))⁻¹ * (b * z ((i0 j).succAbove a)) := by
          rw [dotProduct_smul, smul_eq_mul, mul_inv]
          calc _ = (b⁻¹ * b) * ((l ⬝ᵥ z)⁻¹ * z ((i0 j).succAbove a)) := by rw [inv_mul_cancel₀ b0, one_mul]
            _ = _ := by ring
        rw [this]
        exact mul_mem (inv_mem (sum_mem fun i _ => mul_mem (lL j L ho i) (hz i))) (hz _)
      rw [hQv]
      rcases V with b | q
      · exact key 1 _ one_ne_zero fun a => by rw [one_mul]; exact fL j L ho b a
      · obtain ⟨b, b0, hb⟩ := xL j L ho q.1 q.2
        exact key b _ b0.ne' hb

end

end glue

end PT4.Jc

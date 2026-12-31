/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.MarkedFacets
public import Library.FacetFamilyDim.FromHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The block of one family.
The fields of `Rlz` give the polytope, but for two clauses: each form H_n is a facet form, and different names give different forms. Both are read at one corner on n (`kf_simple`, `jf_simple`), for a corner is on exactly the D + 1 forms H_(v m), and these fix it. (P1) is this list. (P2) The two ends of an edge l of the table are the only vertices on the D forms of l, so each edge of the table is an edge of the polytope, and the table is connected. (P3) is the clause `fk`, since each form is on a corner. (P4) Let n be on the corner v. One of the D edges at v lies on n, since D >= 2, and its other end is a second corner on n. In `block` the forms of the faces are the sums of the facet forms, as in the theorem `famFacet_of_host`, whose first half is used again here because it is not a statement of its own there; then `real_fam`.

Notes on the statements. One table for all y; every y in S; no compactness. No cited theorem.

=== STATEMENTS
* rlz_top : a family with the table `Rlz` and regular data is a `TopFam` with (P4); the vertices A are the bottom vertices, the facet `none` contains exactly them.
* block : For each regular family F_y of D-polytopes with one lattice, D >= 2, there is such a family of (D+1)-polytopes whose bottom facet is F_y.
* comb_P4 : (P4) for the table of a block
-/

/-! # Faces any dim: block

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dma

open PT4.Dm PT4.Dm.Prm PT4.Fp PT4.Jc PT4.Fdm PT4.GConv PT4.Mk

open PT4Fin (Eh hom)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

section

variable {σ : Type} {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype B]

/-- the vertices of the block -/
def bx (f : Basic E0 H0 → B → EV (D + 2)) (u : Basic E0 H0 → G → EV (D + 2)) (y : Basic E0 H0) : B ⊕ G → EV (D + 2) := Sum.elim (f y) (u y)

/-- the forms of the block; `none` is the bottom -/
def bl (ph : EV (D + 2)) (H : Basic E0 H0 → N → EV (D + 2)) (y : Basic E0 H0) : Option N → EV (D + 2) := fun o => o.elim ph (H y)

/-- the table of the block -/
def bZ (C : Comb D G N L B) : Option N → B ⊕ G → Prop
  | none, .inl _ => True
  | none, .inr _ => False
  | some n, .inl b => C.Zn n b
  | some n, .inr v => ∃ m, C.Hv v m = n

variable {C : Comb D G N L B} {H : Basic E0 H0 → N → EV (D + 2)} {ph s : EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}

theorem comb_edg (C : Comb D G N L B) (l : L) : Edg (bZ C) (C.e0 l) (C.e1 l) := by
  have t0 : ∀ i, ∃ m, C.Hv (C.e0 l) m = C.tri l i := fun i => by obtain ⟨a, ha⟩ := C.at0 l; exact ⟨C.q _ a i, by rw [C.qt, ha]⟩
  have t1 : ∀ i, ∃ m, C.Hv (C.e1 l) m = C.tri l i := fun i => by obtain ⟨a, ha⟩ := C.at1 l; exact ⟨C.q _ a i, by rw [C.qt, ha]⟩
  refine ⟨C.ne l, fun w hw => ?_⟩
  rcases w with b | v
  · obtain ⟨i, hi⟩ := C.bz l b
    exact absurd (hw (some (C.tri l i)) (t0 i) (t1 i)) hi
  · rcases C.only l v fun i => hw (some (C.tri l i)) (t0 i) (t1 i) with q | q
    · exact .inl (by rw [q])
    · exact .inr (by rw [q])

theorem edg_symm {A G Φ : Type} {Z : Φ → A ⊕ G → Prop} {g g' : G} (h : Edg Z g g') : Edg Z g' g := ⟨h.1.symm, fun u hu => (h.2 u fun f a b => hu f b a).symm⟩

/-- (P4) for the table of a block -/
theorem comb_P4 (hD : 2 ≤ D) (C : Comb D G N L B) : P4 (bZ C) := by
  classical
  rintro (_ | n) v h
  · exact h.elim
  obtain ⟨m, rfl⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : Fin D, a.castSucc ≠ m := by
    by_cases k : m.1 = 0
    · exact ⟨⟨1, by omega⟩, fun q => by have := congrArg Fin.val q; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun q => by have := congrArg Fin.val q; simp at this; omega⟩
  obtain ⟨i, hi⟩ : ∃ i, C.q v a i = m := by
    have e : Finset.univ.image (C.q v a) = Finset.univ.erase a.castSucc := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_erase.2 ⟨C.qa v a i, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ (C.qi v a), Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have : m ∈ Finset.univ.image (C.q v a) := by rw [e]; exact Finset.mem_erase.2 ⟨ha.symm, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this; exact ⟨i, hi⟩
  have t : C.Hv v m = C.tri (C.ed v a) i := by rw [← hi, C.qt]
  have ne := C.ne (C.ed v a)
  rw [t]
  rcases C.ends v a with q | q
  · refine ⟨C.e1 (C.ed v a), fun k => ne (by rw [← q, k]), ?_⟩
    obtain ⟨b, hb⟩ := C.at1 (C.ed v a); exact ⟨C.q _ b i, by rw [C.qt, hb]⟩
  · refine ⟨C.e0 (C.ed v a), fun k => ne (by rw [k, ← q]), ?_⟩
    obtain ⟨b, hb⟩ := C.at0 (C.ed v a); exact ⟨C.q _ b i, by rw [C.qt, hb]⟩

/-- THE BLOCK IS AN OPEN FAMILY -/
theorem rlz_top [Nonempty L] (R : ∀ y, Rlz C (H y) ph s (u y) (f y)) (hn : ∀ n, ∃ b, ¬ C.Zn n b)
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (pr : ∀ a, Reg E0 H0 fun _ => ph a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a) :
    TopFam E0 H0 (bx f u) (bl ph H) (bZ C) := by
  have tab : ∀ y o v, 0 ≤ bl ph H y o ⬝ᵥ bx f u y v ∧ (bl ph H y o ⬝ᵥ bx f u y v = 0 ↔ bZ C o v) := by
    rintro y (_ | n) (b | v)
    · exact ⟨((R y).fp b).ge, iff_of_true ((R y).fp b) trivial⟩
    · exact ⟨((R y).up v).le, iff_of_false ((R y).up v).ne' id⟩
    · exact (R y).fn n b
    · exact (R y).un n v
  have comp : ∀ y z, (∀ o, 0 ≤ bl ph H y o ⬝ᵥ z) → ∃ c : B ⊕ G → ℝ, (∀ i, 0 ≤ c i) ∧ z = ∑ i, c i • bx f u y i := fun y z hz => by
    obtain ⟨c, d, c0, d0, e⟩ := (R y).comp z (fun n => hz (some n)) (hz none)
    refine ⟨Sum.elim d c, by rintro (b | v); exacts [d0 b, c0 v], ?_⟩
    rw [Fintype.sum_sum_type]; exact e.trans (add_comm _ _)
  have ex : ∀ n, ∃ v m, C.Hv v m = n := C.cov
  have hz : ∀ y v o, bl ph H y o ⬝ᵥ bx f u y (.inr v) = 0 ↔ ∃ m, some (C.Hv v m) = o := fun y v o => by
    rw [(tab y o _).2]
    rcases o with _ | n
    · exact ⟨fun h => h.elim, fun ⟨m, hm⟩ => by simp at hm⟩
    · exact exists_congr fun m => by rw [Option.some_inj]
  have hi : ∀ v, Function.Injective fun m => some (C.Hv v m) := fun v => (Option.some_injective _).comp (C.hv v)
  have hs : ∀ y v, s ⬝ᵥ bx f u y (.inr v) ≠ 0 := fun y v => by rw [show s ⬝ᵥ bx f u y (.inr v) = 1 from (R y).us v]; exact one_ne_zero
  have kv : ∀ y v z, (∀ m, bl ph H y (some (C.Hv v m)) ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • bx f u y (.inr v) := fun y v z h => (R y).uk v z h
  have nz : ∀ y o, ∃ i, 0 < bl ph H y o ⬝ᵥ bx f u y i := by
    rintro y (_ | n)
    · obtain ⟨l⟩ := ‹Nonempty L›; exact ⟨.inr (C.e0 l), (R y).up _⟩
    · obtain ⟨b, hb⟩ := hn n
      exact ⟨.inl b, lt_of_le_of_ne ((R y).fn n b).1 fun q => hb (((R y).fn n b).2.1 q.symm)⟩
  have pol : ∀ y, Pol (bx f u y) (bl ph H y) := fun y => by
    refine ⟨fun o v => (tab y o v).1, ⟨s, by rintro (b | v); exacts [by rw [show s ⬝ᵥ bx f u y (.inl b) = 1 from (R y).fs b]; exact one_pos, by rw [show s ⬝ᵥ bx f u y (.inr v) = 1 from (R y).us v]; exact one_pos]⟩, nz y, ?_, ?_, ?_, ?_, comp y⟩
    · rintro (b | v) z h
      · exact (R y).fk b z fun n k => h (some n) ((tab y (some n) (.inl b)).2.2 k)
      · exact kv y v z fun m => h _ ((hz y v _).2 ⟨m, rfl⟩)
    · rintro (_ | n) z h
      · exact (R y).k0 z fun b => h (.inl b) ((R y).fp b)
      · obtain ⟨v, m, rfl⟩ := ex n
        exact kf_simple (hv := fun m => some (C.Hv v m)) (fun o v => (tab y o v).1) (comp y) (hi v) (hz y v) (kv y v) (hs y v) m z h
    · -- different vertices
      have one : ∀ i, s ⬝ᵥ bx f u y i = 1 := by rintro (b | v); exacts [(R y).fs b, (R y).us v]
      intro i j c h
      have c1 : c = 1 := by have := congrArg (s ⬝ᵥ ·) h; simp only [dotProduct_smul, one, smul_eq_mul, mul_one] at this; exact this.symm
      rw [c1, one_smul] at h
      have e : ∀ o, bZ C o i ↔ bZ C o j := fun o => by rw [← (tab y o i).2, ← (tab y o j).2, h]
      rcases i with b | v <;> rcases j with b' | v'
      · rw [C.fi b b' fun n k => (e (some n)).1 k]
      · exact ((e none).1 trivial).elim
      · exact ((e none).2 trivial).elim
      · rw [C.inj v' v fun m => (e (some _)).2 ⟨m, rfl⟩]
    · -- different forms
      rintro o o' c h
      rcases o with _ | n
      · rcases o' with _ | n'
        · rfl
        · obtain ⟨v, m, rfl⟩ := ex n'
          have a := (hz y v (some (C.Hv v m))).2 ⟨m, rfl⟩
          rw [h, smul_dotProduct] at a
          have c0 : c = 0 := (smul_eq_zero.1 a).resolve_right ((R y).up v).ne'
          obtain ⟨i, hi⟩ := nz y (some (C.Hv v m))
          rw [h, c0, zero_smul, zero_dotProduct] at hi; exact absurd hi (lt_irrefl _)
      · obtain ⟨v, m, rfl⟩ := ex n
        exact jf_simple (hv := fun m => some (C.Hv v m)) (hi v) (hz y v) (kv y v) (hs y v) h
  refine ⟨pol, fun y o v => (tab y o v).2, ?_, ?_, fun v => ?_, ⟨fun g g' => ?_, ?_⟩, fun y b z h => ?_⟩
  · rintro (b | v) a; exacts [fr b a, ur v a]
  · rintro (_ | n) a; exacts [pr a, Hr n a]
  · have e : {o // bZ C o (.inr v)} ≃ Fin (D + 1) := (Equiv.ofBijective (fun m : Fin (D + 1) => (⟨some (C.Hv v m), m, rfl⟩ : {o // bZ C o (.inr v)})) ⟨fun m m' q => hi v (congrArg Subtype.val q), by
      rintro ⟨_ | n, hn⟩
      · exact hn.elim
      · obtain ⟨m, hm⟩ := hn; exact ⟨m, Subtype.ext (congrArg some hm)⟩⟩).symm
    rw [Nat.card_congr e]; simp
  · refine Relation.ReflTransGen.mono (p := Edg (bZ C)) ?_ _ _ (C.con g g')
    rintro v w ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [comb_edg C l, edg_symm (comb_edg C l)]
  · obtain ⟨l⟩ := ‹Nonempty L›; exact ⟨_, _, comb_edg C l⟩
  · refine (R y).fk b z fun n k => h (some n) k ?_
    obtain ⟨v, m, hm⟩ := ex n; exact ⟨v, m, hm⟩

end

/-- THE BLOCK OF A FAMILY -/
theorem block {D : ℕ} (hD : 2 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} (hne : (Basic E H).Nonempty) {O : Type} [Fintype O] {F : Basic E H → O → Fin D → ℝ} (hF : ∀ y, IsPolytope (F y))
    (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E H fun y => F y i k) :
    ∃ (G Φ : Type) (_ : Fintype G) (_ : Fintype Φ) (x : Basic E H → O ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → O ⊕ G → Prop), TopFam E H x l Z ∧ P4 Z ∧ Mark x Z F id := by
  classical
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
        rw [ite_eq_left g1] at this
        exact g2 ((hn g j b).2.1 this)
      · split_ifs with q
        exacts [(hn g j b).2.2 (q h), rfl]
    gen := fun y hy => fac_genB (hF j) fun Z hZ hr => by
      have vZ := (hs j Z).2 hZ
      have rZ : rk x Z = D := by rw [← rk_eqB (hs j) h0 vZ]; exact hr
      refine ⟨n ⟨Z, vZ, rZ⟩ j, hn ⟨Z, vZ, rZ⟩ j, ?_⟩
      have := hy ⟨Z, vZ, by omega, rZ.le⟩
      rw [ala, Finset.sum_eq_single (⟨Z, vZ, rZ⟩ : Fa) (fun g _ hg => ite_eq_right fun q => hg (Subtype.ext (eq_of_rk vZ q (by rw [g.2.2, rZ])).symm)) (by simp)] at this
      rwa [ite_eq_left (show Z ⊆ Z from le_rfl)] at this
    sp := fun Df h => hom_spB (hF j) Df h }
  have : Fintype (Flg x D) := Fintype.ofFinite _
  have : Fintype (Fcs x D) := Fintype.ofFinite _
  obtain ⟨L, Lf, Ln, C, c1, c2, c3⟩ := flag_comb r4 h0 h1 hD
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
  have : Fintype L := Fintype.ofFinite _
  have bn : ∀ m, ∃ b, ¬ C.Zn m b := by
    have b0 : Nonempty O := by
      by_contra q; rw [not_nonempty_iff] at q
      have : (Set.univ : Set O) = ∅ := Set.eq_empty_of_isEmpty _
      have r0 : rk x ∅ = 0 := by simp [rk]
      rw [this, r0] at r4; omega
    rintro (τ | o)
    · by_contra q; push Not at q
      have : τ.1 = Set.univ := Set.eq_univ_of_forall fun b => (c2 τ b).1 (q b)
      have h := τ.2.2.2
      rw [this, r4] at h; omega
    · obtain ⟨b⟩ := b0; exact ⟨b, c3 o b⟩
  refine ⟨Flg x D, Option (Fcs x D ⊕ Unit), inferInstance, inferInstance, bx (fun y b => Prm.em (hom (F y) b) 0) u, bl (pht D) fun y => Hf (fun τ : Fcs x D => rk x τ.1) (al y) (ε y), bZ C,
    rlz_top hu bn Hr (fun a => sg _ a) (u_reg hu Hr fun a => sg _ a) (fun b a => em_reg (hom_reg hr b).1 (hom_reg hr b).2 Reg.zero a), comb_P4 hD C, Function.injective_id, ⟨none, ?_⟩, fun y => ⟨emL D, fun _ => 1, fun a b h => ?_, fun o => ⟨one_pos, ?_⟩⟩⟩
  · rintro (b | v)
    · exact iff_of_true trivial ⟨b, rfl⟩
    · exact iff_of_false id (by rintro ⟨o, h⟩; exact Sum.inr_ne_inl h)
  · have := congrArg pr h; change pr (Prm.em a 0) = pr (Prm.em b 0) at this; rwa [pr_em, pr_em] at this
  · rw [one_smul]; rfl

end PT4.Dma

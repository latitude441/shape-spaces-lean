/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.AllChoices
public import Library.FacetsJointCompact.Fan
public import Library.FacetsJointCompact.Start
public import Library.FacetsJointCompact.Triangles
public import Library.FacetsJointCompact.GrowForms
public import Library.FacetsJointCompact.SmallExtensionAll
public import Library.FacetsJointCompact.Move
public import Library.FacetsJointCompact.Push
public import Library.FacetsJointCompact.RealCompact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S = Basic E H, compact, not empty; m >= 2 marked lists g_j(y), regular in y; j0 the base facet.

The exact theorem for m >= 2 marked facets over a compact basic set.
"Only if" for all choices is `real_all`. The lists of a realized family are 3-polytopes with the lists L_j (`real_fac`) and occur (`real_sys`), so these two are not hypotheses. If the members occur there are continuous forms (`forms_cls`), and corners exist, so "all" gives "one". For a contractible S use `null_pull` with the contraction.
HYPOTHESES. m >= 2 is needed: for one facet c_1 = p and the first column is not defined. S not empty is needed: for S empty nothing is asked of the lists L_j, but the condition asks for corners. IsSysM is needed only in the form "all choices", which says nothing if no forms exist.

Notes on the statements. The definitions are imported and not changed. No cited theorem.

=== STATEMENTS
* ExactC, exactC_of, ifC_w, exact_sa, base_free, contr_real, all_one : The exact theorem for m >= 2 marked facets over a compact basic set. S = Basic E H, compact, not empty; m >= 2 marked lists g_j(y), regular in y; j0 the base facet.
* null_sys : The condition gives that the members occur
* contr_null : Over a contractible S the condition holds
-/

/-! # Facets joint compact: exact from weld

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module

set_option linter.unusedSectionVars false

namespace PT4.JqE

open PT4.Jc

open PT4.Jl hiding frm_li

open PT4.Dm PT4.Fp PT4.Jf PT4.Mf PT4.Jk

open PT4.Ari (Basic)

open PT4.Jq hiding mM_li

/-- THE EXACT THEOREM -/
def ExactC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5), 2 ≤ Fintype.card J → (∀ j v a, Reg E H fun y => g y j v a) →
  (RealizedM E H L g ↔ (∀ y j, Fac3 (L j) (g y j)) ∧ NullFrMN j0 L g) ∧ (RealizedM E H L g ↔ (∀ y j, Fac3 (L j) (g y j)) ∧ (∀ y, IsSysM (g y)) ∧ AllFr j0 L g)

/-- Theorem 2 (b), from the last open lemma -/
theorem ifC_w (hW : Weld) : IfC := ifC_of (start_of PT4.JqT.triStep PT4.JqT.growOf) smallExt_all stack fanOf move push hW realC

section

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5}

/-- continuous forms -/
theorem ct_forms [Nonempty S] (J2 : 2 ≤ Fintype.card J) (gc : ∀ j v a, Continuous fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)) :
    ∃ l : J → S → EV 5, (∀ j i, Continuous fun y => l j y i) ∧ ∀ y, PosM (g y) fun j => l j y :=
  forms_cls (PT4.Jl.cont_cls S) J2 gc K (fun y => (sysM_iff J2 (K y)).1 (sys y)) fun j => fac_ne' (K (Classical.arbitrary S) j)

/-- one choice exists, so "all choices" gives "one choice" -/
theorem all_one [Nonempty S] {j0 : J} (J2 : 2 ≤ Fintype.card J) (gc : ∀ j v a, Continuous fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)) (h : AllFr j0 L g) : NullFrMN j0 L g := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨l, l1, l2⟩ := ct_forms J2 gc K sys
  let y0 := Classical.arbitrary S
  have co : ∀ j, ∃ (a b c d : V j) (B B' : Ft (L j)), Cor (fun (f : Ft (L j)) v => v ∈ f.1) a b c d B B' := fun j => by
    obtain ⟨i, hi⟩ := exists_ne j
    obtain ⟨v1⟩ := fac_ne' (K y0 i)
    exact crn_ex (K y0 j) (l1 := l i y0) (l2 := l j y0) ⟨(l2 y0).p i j hi, (l2 y0).z j, (l2 y0).z i, (l2 y0).p j i hi.symm⟩ v1
  choose a b c d B B' C using co
  obtain ⟨A, h1, h2⟩ := h l a b c d B B' l1 l2 C
  exact ⟨l, a, b, c, d, B, B', A, l1, l2, C, h1, h2⟩

/-- the condition gives that the members occur -/
theorem null_sys {j0 : J} (J2 : 2 ≤ Fintype.card J) (K : ∀ y j, Fac3 (L j) (g y j)) (h : NullFrMN j0 L g) (y : S) : IsSysM (g y) := by
  obtain ⟨l, a, b, c, d, B, B', A, -, P, -⟩ := h
  exact (sysM_iff J2 (K y)).2 ⟨_, P y⟩

/-- over a contractible S the condition holds -/
theorem contr_null [ContractibleSpace S] (J2 : 2 ≤ Fintype.card J) (gc : ∀ j v a, Continuous fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)) (j0 : J) : NullFrMN j0 L g := by
  have : Nonempty S := inferInstance
  obtain ⟨l, l1, l2⟩ := ct_forms J2 gc K sys
  obtain ⟨p, ⟨F⟩⟩ := id_nullhomotopic S
  have := null_pull J2 K gc l1 l2 j0 (h := fun z : I × S => F.symm z) F.symm.continuous (x0 := p) (fun y => F.symm.apply_zero y)
  have e : (fun y : S => g (F.symm (1, y))) = g := funext fun y => congrArg g (F.symm.apply_one y)
  exact e ▸ this

end

/-- **THE EXACT THEOREM**, from the last open lemma -/
theorem exactC_of (hW : Weld) : ExactC := by
  intro s _ E H ne co J _ j0 V _ L g J2 gr
  have : Nonempty (Basic E H) := ne.to_subtype
  have gc : ∀ j v a, Continuous fun y => g y j v a := fun j v a => reg_cont (gr j v a)
  have back : (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g → RealizedM E H L g := fun K h => ifC_w hW s E H ne co J j0 V L g J2 gr K (null_sys J2 K h) h
  have all : RealizedM E H L g → AllFr j0 L g := fun R => real_all ne J2 gc R j0
  exact ⟨⟨fun R => ⟨real_fac J2 R, all_one J2 gc (real_fac J2 R) (real_sys R) (all R)⟩, fun h => back h.1 h.2⟩, ⟨fun R => ⟨real_fac J2 R, real_sys R, all R⟩, fun h => back h.1 (all_one J2 gc h.1 h.2.1 h.2.2)⟩⟩

section

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- the same with a semialgebraic homotopy -/
theorem exact_sa (hW : Weld) (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) (j0 : J) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) :
    RealizedM E H L g ↔ (∀ y j, Fac3 (L j) (g y j)) ∧ NullFrMG j0 L g :=
  ⟨fun R => ⟨real_fac J2 R, onlyIfM s E H ne J j0 V L g J2 gr (real_fac J2 R) (real_sys R) R⟩, fun h => ((exactC_of hW s E H ne co J j0 V L g J2 gr).1).2 ⟨h.1, nullFrMG_N h.2⟩⟩

/-- the condition does not depend on the base facet -/
theorem base_free (hW : Weld) (ne : (Basic E H).Nonempty) (co : IsCompact (Basic E H)) (j0 j1 : J) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (h : NullFrMN j0 L g) : NullFrMN j1 L g :=
  ((exactC_of hW s E H ne co J j1 V L g J2 gr).1.1 ((exactC_of hW s E H ne co J j0 V L g J2 gr).1.2 ⟨K, h⟩)).2

/-- over a compact contractible S each regular family whose members occur is realized -/
theorem contr_real (hW : Weld) [ContractibleSpace (Basic E H)] (co : IsCompact (Basic E H)) (j0 : J) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)) : RealizedM E H L g := by
  have : Nonempty (Basic E H) := inferInstance
  exact ((exactC_of hW s E H (Set.nonempty_coe_sort.1 this) co J j0 V L g J2 gr).1).2 ⟨K, contr_null J2 (fun j v a => reg_cont (gr j v a)) K sys j0⟩

end

end PT4.JqE

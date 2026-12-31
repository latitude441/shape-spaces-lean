/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Cutface
public import Library.TwoFacetsJointAnyDim.Definitions
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.TwoFacetsJoint.NullToSteps
public import Library.TwoFacetsJoint.If
public import Library.TwoFacetsJoint.Rigid
public import Library.TwoPolygonsJointAll.SmallSteps
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoFacetsJoint.FrameMapDefs
public import Library.FacesAnyDim.FamilySum
public import Library.FacesAnyDim.Block
public import Library.FacesAnyDim.Glue
public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.FacetsJointOnlyIf.Defs
public import Library.FacetsJointOnlyIf.FrameNull
public import Library.FacetsJointOnlyIf.Tokens
public import Library.FacetsJointOnlyIf.WhichLists
public import Library.TwoFacetsJoint.CornerChange
public import Library.TwoFacetsJoint.FullTurn
public import Library.FacetsJointOnlyIf.Sphere
public import Library.FacetsJointCompact.AllChoices
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.FacetsJointCompact.Exact
public import Library.FacetsJointOnlyIf.Pairs
public import Library.MarkedMixCompact.TwoPolygons
public import Library.DisjointFacesFree.FacetLists
public import Library.DisjointFacesFree.EdgeLemmas

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
All other vertices are made simple, every dimension.
WORDS. `FamT E H xi BB x l Z e`: a regular family over S of polytope cones in R^n with one table Z; e names the marked vertices, which are the vectors xi_y(m); (mp) for each face the marked vertices on it are a face; (con) the other vertices are connected by edges with such ends; (un) there is one; (cl) each set of marked vertices in BB is a face. `Nb v`: v is on an edge with an unmarked vertex. `G3 v`: the forms at v that are 0 at some unmarked vertex have only the line of v as common zeros.
The cut: h = a - eps b, a the sum of the forms of t, b >= 0 with the zeros t and marked (mp), eps regular and small. (con): the new vertices are the vertices of the facet h = 0 with b > 0, so they are connected (`conn_in`); an edge with an end in t is replaced by a step to such a vertex. Phase 1: if a marked v is on an edge [v, q], q unmarked, cut at this edge: the facets through v and q leave only span(v, q), and h(v) = 0, h(q) < 0; so `G3 v` holds. `G3` and `Nb` of the other marked vertices stay. Phase 2: call a face with an unmarked vertex bad if the forms on it are dependent. Cut at a bad face of the least codimension k (codimension = the rank of the forms). It is no facet. A bad face of the new polytope inside h = 0 has codimension > k, as h is not a combination of the old forms on it; the others are old bad faces with the same forms, and t is not among them. So the number of bad faces of codimension k goes down, and there are none of a smaller codimension. At the end the forms at an unmarked vertex are independent: D + 1 facets.

Notes on the statements. The marked faces can meet in any way; they need not be facets. No cited theorem.

=== STATEMENTS
* Nb, G3 : All other vertices are made simple, every dimension.
* good_new : a facet with an unmarked vertex keeps one
* g3_edge : The cut at an edge [v, q], v marked
* bad_nf : a bad face is not inside a facet that is inside it
-/

/-! # Two faces meeting: truncation

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Jq

open PT4.Fp (Reg)

open PT4.Fa (Reg.one Reg.zero Reg.dot)

open PT4.Jl (Pol.sw)

section

variable {W Φ : Type}

/-- for each face the marked vertices on it are a face -/
def Mp (Z : Φ → W → Prop) (mk : W → Prop) : Prop := ∀ Ψ : Set Φ, Ψ.Nonempty → ∃ Ψ' : Set Φ, ∀ v, On Z Ψ' v ↔ mk v ∧ On Z Ψ v

/-- a step between unmarked vertices -/
def US (Z : Φ → W → Prop) (mk : W → Prop) (a b : W) : Prop := ¬ mk a ∧ ¬ mk b ∧ Ed Z a b

def Nb (Z : Φ → W → Prop) (mk : W → Prop) (v : W) : Prop := ∃ q, ¬ mk q ∧ Ed Z v q

def G3 {n : ℕ} (x : W → EV n) (l : Φ → EV n) (Z : Φ → W → Prop) (mk : W → Prop) (v : W) : Prop := ∀ z, (∀ f, Z f v → (∃ q, ¬ mk q ∧ Z f q) → l f ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • x v

/-- the set B is a face -/
def Cl {M : Type} (Z : Φ → W → Prop) (e : M → W) (B : Set M) : Prop := ∀ v, (∀ f, (∀ b ∈ B, Z f (e b)) → Z f v) → ∃ b ∈ B, v = e b

/-- the marked vertices of t stay, the others are cut off -/
def cN (Z : Φ → W → Prop) (mk : W → Prop) (T : Set Φ) (w : W) : Prop := On Z T w ∧ ¬ mk w

def cO (Z : Φ → W → Prop) (mk : W → Prop) (T : Set Φ) (w : W) : Prop := On Z T w ∧ mk w

def mk' (Z : Φ → W → Prop) (mk : W → Prop) (T : Set Φ) : EW Z (cN Z mk T) (cO Z mk T) → Prop := Sum.elim (fun w => mk w.1) fun _ => False

abbrev eT (Z : Φ → W → Prop) (mk : W → Prop) (T : Set Φ) : Option Φ → EW Z (cN Z mk T) (cO Z mk T) → Prop := eZ Z (cN Z mk T) (cO Z mk T)

variable {Z : Φ → W → Prop} {mk : W → Prop} {T : Set Φ}

theorem off {w : W} (h : ¬ On Z T w) : ¬ cN Z mk T w ∧ ¬ cO Z mk T w := ⟨fun k => h k.1, fun k => h k.1⟩

theorem nmk (r) : ¬ mk' Z mk T (.inr r) := fun h => h

theorem mp_new (hT : T.Nonempty) (hm : Mp Z mk) : Mp (eT Z mk T) (mk' Z mk T) := fun Ψ hΨ => by
  obtain ⟨Ψ1, h1⟩ := hm {f | some f ∈ Ψ ∨ (none ∈ Ψ ∧ f ∈ T)} (by
    obtain ⟨_ | f, h⟩ := hΨ
    · obtain ⟨f, hf⟩ := hT; exact ⟨f, .inr ⟨h, hf⟩⟩
    · exact ⟨f, .inl h⟩)
  refine ⟨{o | ∃ f ∈ Ψ1, o = some f}, ?_⟩
  rintro (a | r)
  · have e1 : On (eT Z mk T) {o | ∃ f ∈ Ψ1, o = some f} (.inl a) ↔ On Z Ψ1 a.1 := ⟨fun h f hf => h (some f) ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩
    rw [e1, h1]
    refine and_congr_right fun (ma : mk a.1) => ⟨fun h => ?_, fun h => ?_⟩
    · rintro (_ | f) hf
      · exact ⟨fun f hf' => h f (.inr ⟨hf, hf'⟩), ma⟩
      · exact h f (.inl hf)
    · rintro f (hf | ⟨h0, hf⟩)
      · exact h (some f) hf
      · exact (h none h0).1 f hf
  · refine iff_of_false (fun h => ?_) fun h => h.1
    exact r.2.1.2 ((h1 r.1.1).1 fun f hf => (h (some f) ⟨f, hf, rfl⟩).1).1

theorem ed_old {u u' : W} (h : ¬ cN Z mk T u) (h' : ¬ cN Z mk T u') (e : Ed Z u u') : Ed (eT Z mk T) (.inl ⟨u, h⟩) (.inl ⟨u', h'⟩) := by
  refine ⟨fun q => e.1 (congrArg (fun z : {w // ¬ cN Z mk T w} => z.1) (Sum.inl_injective q)), ?_⟩
  rintro (v | r) hv
  · rcases e.2 v.1 fun f a b => hv (some f) a b with q | q
    exacts [.inl (congrArg _ (Subtype.ext q)), .inr (congrArg _ (Subtype.ext q))]
  · rcases e.2 r.1.1 fun f a b => (hv (some f) a b).1 with q | q
    exacts [(h (q ▸ r.2.1)).elim, (h' (q ▸ r.2.1)).elim]

theorem ed_new {q u : W} (r : cN Z mk T q ∧ (¬ cN Z mk T u ∧ ¬ cO Z mk T u) ∧ Ed Z q u) : Ed (eT Z mk T) (.inl ⟨u, r.2.1.1⟩) (.inr ⟨(q, u), r⟩) := by
  refine ⟨(fun h => by cases h), ?_⟩
  rintro (v | r') hv
  · rcases r.2.2.2 v.1 fun f a b => hv (some f) b ⟨a, b⟩ with k | k
    · exact (v.2 (k ▸ r.1)).elim
    · exact .inl (congrArg _ (Subtype.ext k))
  · refine .inr (congrArg _ (Subtype.ext (Prod.ext ?_ ?_)))
    · exact (r.2.2.2 r'.1.1 fun f a b => (hv (some f) b ⟨a, b⟩).1).resolve_right fun k => r.2.1.1 (k ▸ r'.2.1)
    · exact (r.2.2.2 r'.1.2 fun f a b => (hv (some f) b ⟨a, b⟩).2).resolve_left fun k => r'.2.2.1.1 (by rw [k]; exact r.1)

theorem nb_new {v q : W} (hv : ¬ cN Z mk T v) (hq : ¬ mk q) (e : Ed Z v q) (h : ¬ On Z T v ∨ ¬ On Z T q) : Nb (eT Z mk T) (mk' Z mk T) (.inl ⟨v, hv⟩) := by
  by_cases k : On Z T q
  · exact ⟨_, nmk _, ed_new ⟨⟨k, hq⟩, off (h.resolve_right fun k' => k' k), e.symm⟩⟩
  · exact ⟨.inl ⟨q, (off k).1⟩, hq, ed_old hv (off k).1 e⟩

theorem cl_new {M : Type} {e : M → W} {B : Set M} (hB : Cl Z e B) (me : ∀ m, mk (e m)) : Cl (eT Z mk T) (fun m => .inl ⟨e m, fun h => h.2 (me m)⟩) B := by
  rintro (v | r) hv
  · obtain ⟨b, b1, b2⟩ := hB v.1 fun f hf => hv (some f) hf
    exact ⟨b, b1, congrArg _ (Subtype.ext b2)⟩
  · obtain ⟨b, b1, b2⟩ := hB r.1.1 fun f hf => (hv (some f) hf).1
    exact (r.2.1.2 (b2 ▸ me b)).elim

variable [Fintype W] [Fintype Φ] {n : ℕ} {x : W → EV n} {l : Φ → EV n} {h : EV n}

/-- a facet with an unmarked vertex keeps one -/
theorem good_new (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h (cN Z mk T) (cO Z mk T)) {f : Φ} {q : W} (hq : ¬ mk q) (hf : Z f q) : ∃ q', ¬ mk' Z mk T q' ∧ eT Z mk T (some f) q' := by
  by_cases k : On Z T q
  · obtain ⟨w, w1, w2⟩ := C.nf f
    obtain ⟨w', a1, a2⟩ := out_edge P tb C (q := q) ⟨k, hq⟩ w2 {f} (by rintro _ rfl; exact hf) (by rintro _ rfl; exact w1)
    exact ⟨.inr ⟨(q, w'), a2⟩, nmk _, hf, a1 f rfl⟩
  · exact ⟨.inl ⟨q, (off k).1⟩, hq, hf⟩

theorem g3_new (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h (cN Z mk T) (cO Z mk T)) {v : W} (hv : ¬ cN Z mk T v) (g : G3 x l Z mk v) : G3 (ex x Z h (cN Z mk T) (cO Z mk T)) (cm l h) (eT Z mk T) (mk' Z mk T) (.inl ⟨v, hv⟩) :=
  fun z hz => g z fun f hf ⟨_, q1, q2⟩ => hz (some f) hf (good_new P tb C q1 q2)

/-- the cut at an edge [v, q], v marked -/
theorem g3_edge (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {v q : W} (hT : ∀ f, f ∈ T ↔ Z f v ∧ Z f q) (C : CutAt x Z T h (cN Z mk T) (cO Z mk T)) (mv : mk v) (mq : ¬ mk q) (e : Ed Z v q) (hv : ¬ cN Z mk T v) :
    G3 (ex x Z h (cN Z mk T) (cO Z mk T)) (cm l h) (eT Z mk T) (mk' Z mk T) (.inl ⟨v, hv⟩) := fun z hz => by
  obtain ⟨a, b, rfl⟩ := edge_span P tb e (z := z) fun f f1 f2 => hz (some f) f1 (good_new P tb C mq f2)
  have qN : cN Z mk T q := ⟨fun f hf => ((hT f).1 hf).2, mq⟩
  have vO : cO Z mk T v := ⟨fun f hf => ((hT f).1 hf).1, mv⟩
  obtain ⟨f0, -, -⟩ := sepV P tb e.1
  obtain ⟨w, -, w2⟩ := C.nf f0
  obtain ⟨w', -, a2⟩ := out_edge P tb C (q := q) qN w2 ∅ (fun f hf => hf.elim) fun f hf => hf.elim
  have h0 := hz none vO ⟨.inr ⟨(q, w'), a2⟩, nmk _, trivial⟩
  change h ⬝ᵥ (a • x v + b • x q) = 0 at h0
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, (C.sg.zer v).2 vO, smul_zero, zero_add, smul_eq_mul] at h0
  exact ⟨a, by rw [(mul_eq_zero.1 h0).resolve_right ((C.sg.neg q).2 qN).ne, zero_smul, add_zero]; rfl⟩

theorem con_new (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h (cN Z mk T) (cO Z mk T)) {β : EV n} (hβ : ∀ w, 0 ≤ β ⬝ᵥ x w ∧ (β ⬝ᵥ x w = 0 ↔ On Z T w ∧ mk w)) (con : ∀ u u', ¬ mk u → ¬ mk u' → Relation.ReflTransGen (US Z mk) u u') :
    ∀ u u', ¬ mk' Z mk T u → ¬ mk' Z mk T u' → Relation.ReflTransGen (US (eT Z mk T) (mk' Z mk T)) u u' := by
  classical
  have P' := cut_pol' P tb C
  have tb' := fun f w => (e_tab (Z := Z) P tb C.sg f w).2
  -- the new vertices
  have A : ∀ r r', Relation.ReflTransGen (US (eT Z mk T) (mk' Z mk T)) (.inr r) (.inr r') := fun r r' => by
    have pos : ∀ r, 0 < β ⬝ᵥ ex x Z h (cN Z mk T) (cO Z mk T) (.inr r) := fun r => by
      show 0 < β ⬝ᵥ cp x h r.1.1 r.1.2
      rw [cp_dot]
      refine add_pos_of_pos_of_nonneg (mul_pos (C.sg.gt r.2.2.1.1 r.2.2.1.2) (lt_of_le_of_ne (hβ _).1 fun k => r.2.1.2 ((hβ _).2.1 k.symm).2)) (mul_nonneg ?_ (hβ _).1)
      have := (C.sg.neg _).2 r.2.1; linarith
    have key := conn_in P' tb' {none} β (v := .inr r) (w := .inr r') (by rintro _ rfl; trivial) (by rintro _ rfl; trivial) (pos r) (pos r')
    have nm : ∀ a, On (eT Z mk T) {none} a → 0 < β ⬝ᵥ ex x Z h (cN Z mk T) (cO Z mk T) a → ¬ mk' Z mk T a := by
      rintro (a | a) a1 a2
      · exact fun _ => a2.ne' ((hβ _).2.2 (a1 none rfl))
      · exact fun h => h
    have up : ∀ u, Relation.ReflTransGen (StepIn (ex x Z h (cN Z mk T) (cO Z mk T)) (eT Z mk T) {none} β) (.inr r) u → Relation.ReflTransGen (US (eT Z mk T) (mk' Z mk T)) (.inr r) u := fun u k => by
      induction k with
      | refl => exact .refl
      | tail _ s ih => exact ih.tail ⟨nm _ s.2.1.1 s.2.1.2, nm _ s.2.2.1 s.2.2.2, s.1⟩
    exact up _ key
  -- the images of an old vertex
  let im : W → EW Z (cN Z mk T) (cO Z mk T) → Prop := fun a u => (∃ h, u = .inl ⟨a, h⟩) ∨ cN Z mk T a ∧ ∃ r, u = .inr r
  have st : ∀ a b, US Z mk a b → ∀ A B, im a A → im b B → Relation.ReflTransGen (US (eT Z mk T) (mk' Z mk T)) A B := by
    rintro a b ⟨ma, mb, e⟩ A' B' (⟨ha, rfl⟩ | ⟨ha, r, rfl⟩) (⟨hb, rfl⟩ | ⟨hb, r', rfl⟩)
    · exact .single ⟨ma, mb, ed_old ha hb e⟩
    · have a0 : ¬ On Z T a := fun k => ha ⟨k, ma⟩
      exact .head ⟨ma, nmk _, ed_new (q := b) (u := a) ⟨hb, off a0, e.symm⟩⟩ (A _ _)
    · have b0 : ¬ On Z T b := fun k => hb ⟨k, mb⟩
      exact .tail (A _ _) ⟨nmk _, mb, (ed_new (q := a) (u := b) ⟨ha, off b0, e⟩).symm⟩
    · exact A _ _
  have ne : ∀ a, ∃ u, im a u := fun a => by
    by_cases ha : cN Z mk T a
    · obtain ⟨f, -⟩ := (show ∃ f, l f ⬝ᵥ x a ≠ 0 by
        by_contra k; push Not at k
        exact (lst_of P tb).x0 a ((lst_of P tb).pt _ k))
      obtain ⟨w, -, w2⟩ := C.nf f
      obtain ⟨w', -, a2⟩ := out_edge P tb C (q := a) ha w2 ∅ (fun f hf => hf.elim) fun f hf => hf.elim
      exact ⟨.inr ⟨(a, w'), a2⟩, .inr ⟨ha, _, rfl⟩⟩
    · exact ⟨.inl ⟨a, ha⟩, .inl ⟨ha, rfl⟩⟩
  have sa : ∀ a A' B', im a A' → im a B' → Relation.ReflTransGen (US (eT Z mk T) (mk' Z mk T)) A' B' := by
    rintro a _ _ (⟨h1, rfl⟩ | ⟨h1, r, rfl⟩) (⟨h2, rfl⟩ | ⟨h2, r', rfl⟩)
    exacts [.refl, (h1 h2).elim, (h2 h1).elim, A _ _]
  have path : ∀ a b, Relation.ReflTransGen (US Z mk) a b → ∀ A B, im a A → im b B → Relation.ReflTransGen (US (eT Z mk T) (mk' Z mk T)) A B := fun a b p => by
    induction p with
    | refl => exact sa a
    | tail _ s ih =>
      intro A' B' hA hB
      obtain ⟨u, hu⟩ := ne _
      exact (ih A' u hA hu).trans (st _ _ s u B' hu hB)
  have src : ∀ u, ¬ mk' Z mk T u → ∃ a, ¬ mk a ∧ im a u := by
    rintro (a | r) hu
    · exact ⟨a.1, hu, .inl ⟨a.2, rfl⟩⟩
    · exact ⟨r.1.1, r.2.1.2, .inr ⟨r.2.1, r, rfl⟩⟩
  intro u u' hu hu'
  obtain ⟨a, a1, a2⟩ := src u hu
  obtain ⟨b, b1, b2⟩ := src u' hu'
  exact path a b (con a b a1 b1) u u' a2 b2

/-! ## 2. The bad faces -/
/-- a face, given by the list of its facets, with an unmarked vertex and dependent forms -/
def Bad (l : Φ → EV n) (Z : Φ → W → Prop) (mk : W → Prop) (Ψ : Set Φ) : Prop := (∀ g, (∀ v, On Z Ψ v → Z g v) → g ∈ Ψ) ∧ (∃ q, ¬ mk q ∧ On Z Ψ q) ∧ ¬ LinearIndependent ℝ fun f : Ψ => l f.1

noncomputable def cd (l : Φ → EV n) (Ψ : Set Φ) : ℕ := finrank ℝ (Submodule.span ℝ (l '' Ψ))

/-- a bad face is not inside a facet that is inside it -/
theorem bad_nf (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (hT : Bad l Z mk T) (f : Φ) : ∃ w, Z f w ∧ ¬ On Z T w := by
  by_contra k; push Not at k
  have e : ∀ g ∈ T, g = f := fun g hg => by
    obtain ⟨c, hc⟩ := P.kf f (l g) fun w hw => (tb g w).2 (k w ((tb f w).1 hw) g hg)
    exact P.jf f g c hc
  refine hT.2.2 ?_
  have : Subsingleton T := ⟨fun a b => Subtype.ext ((e a.1 a.2).trans (e b.1 b.2).symm)⟩
  refine linearIndependent_subsingleton_index_iff _ |>.2 fun g q => ?_
  obtain ⟨w, hw⟩ := P.nz g.1
  rw [q, zero_dotProduct] at hw; exact lt_irrefl _ hw

theorem bad_new (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h (cN Z mk T) (cO Z mk T)) {Ψ' : Set (Option Φ)} (hb : Bad (cm l h) (eT Z mk T) (mk' Z mk T) Ψ') :
    Bad l Z mk (some ⁻¹' Ψ') ∧ ((none ∉ Ψ' ∧ some ⁻¹' Ψ' ≠ T ∧ cd (cm l h) Ψ' = cd l (some ⁻¹' Ψ')) ∨ cd l (some ⁻¹' Ψ') < cd (cm l h) Ψ') := by
  obtain ⟨c1, ⟨q', q1, q2⟩, c3⟩ := hb
  have cs : ∀ g, (∀ v, On Z (some ⁻¹' Ψ') v → Z g v) → g ∈ some ⁻¹' Ψ' := fun g hg => c1 (some g) (by
    rintro (v | r) hv
    · exact hg v.1 fun f hf => hv (some f) hf
    · exact ⟨hg _ fun f hf => (hv (some f) hf).1, hg _ fun f hf => (hv (some f) hf).2⟩)
  have um : ∃ q, ¬ mk q ∧ On Z (some ⁻¹' Ψ') q := by
    rcases q' with v | r
    · exact ⟨v.1, q1, fun f hf => q2 (some f) hf⟩
    · exact ⟨r.1.1, r.2.1.2, fun f hf => (q2 (some f) hf).1⟩
  by_cases k : none ∈ Ψ'
  · -- inside the new facet
    obtain ⟨r, rfl⟩ : ∃ r, q' = .inr r := by
      rcases q' with v | r
      · exact (q1 (q2 none k).2).elim
      · exact ⟨r, rfl⟩
    have h0 : h ∉ Submodule.span ℝ (l '' (some ⁻¹' Ψ')) := fun m => by
      have : Submodule.span ℝ (l '' (some ⁻¹' Ψ')) ≤ LinearMap.ker (vd (x r.1.1)) := Submodule.span_le.2 (by
        rintro _ ⟨f, hf, rfl⟩
        show x r.1.1 ⬝ᵥ l f = 0
        rw [dotProduct_comm]; exact (tb _ _).2 (q2 (some f) hf).1)
      have : x r.1.1 ⬝ᵥ h = 0 := this m
      rw [dotProduct_comm] at this
      exact ((C.sg.neg _).2 r.2.1).ne this
    have im : cm l h '' Ψ' = insert h (l '' (some ⁻¹' Ψ')) := by
      ext z; constructor
      · rintro ⟨_ | f, hf, rfl⟩; exacts [.inl rfl, .inr ⟨f, hf, rfl⟩]
      · rintro (rfl | ⟨f, hf, rfl⟩); exacts [⟨none, k, rfl⟩, ⟨some f, hf, rfl⟩]
    refine ⟨⟨cs, um, fun li => c3 ?_⟩, .inr ?_⟩
    · -- independent after h is added
      have li' : LinearIndepOn ℝ (cm l h) (some '' (some ⁻¹' Ψ')) := by
        rw [LinearIndepOn, ← linearIndependent_equiv (Equiv.Set.image _ (some ⁻¹' Ψ') (Option.some_injective _))]
        exact li
      have := li'.insert (x := none) (by
        rw [Set.image_image]; exact h0)
      refine this.mono ?_
      rintro (_ | f) hf; exacts [.inl rfl, .inr ⟨f, hf, rfl⟩]
    · unfold cd
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (Submodule.span_mono (by rw [im]; exact Set.subset_insert _ _)) fun q => h0 ?_)
      rw [q, im]; exact Submodule.subset_span (.inl rfl)
  · have e : Ψ' = some '' (some ⁻¹' Ψ') := by
      ext o; constructor
      · intro ho; rcases o with _ | f; exacts [(k ho).elim, ⟨f, ho, rfl⟩]
      · rintro ⟨f, hf, rfl⟩; exact hf
    refine ⟨⟨cs, um, fun li => c3 ?_⟩, .inl ⟨k, fun q => k (c1 none ?_), ?_⟩⟩
    · have li' : LinearIndepOn ℝ (cm l h) (some '' (some ⁻¹' Ψ')) := by
        rw [LinearIndepOn, ← linearIndependent_equiv (Equiv.Set.image _ (some ⁻¹' Ψ') (Option.some_injective _))]
        exact li
      rw [← e] at li'; exact li'
    · rintro (v | r) hv
      · have : On Z T v.1 := fun f hf => hv (some f) (by rw [← q] at hf; exact hf)
        exact ⟨this, by by_contra m; exact v.2 ⟨this, m⟩⟩
      · trivial
    · unfold cd
      conv_lhs => rw [e, Set.image_image]
      rfl

end

end PT4.Fac

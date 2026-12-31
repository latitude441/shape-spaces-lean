/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Core

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: group carrier

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.G Set

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.Syd (Ed pE IsMirror NoFix sh TA chE)

open PT4.Dm (EV Pol)

open PT4Fin (IsFacet Eh hom)

open PT4.Jc (Edg)

open PT4.Gf (av GAct)

set_option linter.unusedSectionVars false

namespace PL.N1

/-- an edge of the graph Γ_0 of the polytope with the vertices X: a face with two vertices, both in V0 -/
def Edge0 {V : Type} {d : ℕ} (X : V → Fin d → ℝ) (V0 : Set V) (a b : V) : Prop := a ∈ V0 ∧ b ∈ V0 ∧ a ≠ b ∧ IsFace X {a, b}

/-- the forms of the facets that contain a and a vertex in V0 -/
def Forms0 {V : Type} {d : ℕ} (X : V → Fin d → ℝ) (V0 : Set V) (a : V) : Set (Dual ℝ (Eh d)) :=
  {f | ∃ F, IsFacet X F ∧ a ∈ F ∧ (F ∩ V0).Nonempty ∧ ∀ b, 0 ≤ f (1, X b) ∧ (f (1, X b) = 0 ↔ b ∈ F)}

/-- A G-CARRIER over the set S -/
structure GCarrier {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) {ν : Type} (S : Set (ν → ℝ)) [MulAction G S] {V : Type} [Fintype V] (pm : G →* Equiv.Perm V)
    (X : S → V → Fin d → ℝ) (V0 : Set V) : Prop where
  poly : ∀ y, IsPolytope (X y)
  reg : ∀ a k, Reg (Subtype.val : S → ν → ℝ) fun y => X y a k
  latt : ∀ y y', IsCombIso (X y) (X y') (Equiv.refl V)
  equi : ∀ g y a, pE (X (g • y) (pm g a)) = ρ g (pE (X y a))
  inv : ∀ g, ∀ a ∈ V0, pm g a ∈ V0
  P1 : ∀ y, ∀ v ∈ V0, {F | IsFacet (X y) F ∧ v ∈ F}.ncard = d
  P2 : ∀ y, ∀ v ∈ V0, ∀ w ∈ V0, Relation.ReflTransGen (Edge0 (X y) V0) v w
  P3 : ∀ y, ∀ a ∉ V0, finrank ℝ (Submodule.span ℝ (Forms0 (X y) V0 a)) = d
  G1 : ∀ g, ∀ a ∈ V0, pm g a = a → g = 1
  G2 : ∀ y a b c, Edge0 (X y) V0 a b → Edge0 (X y) V0 a c → b ≠ c → ∀ g, pm g '' {a, b} ≠ {a, c}
  G3 : ∀ y a b, Edge0 (X y) V0 a b → ∀ g, g ≠ 1 → pm g '' {a, b} = {a, b} → IsMirror (ρ g) ∧ ∀ F, IsFacet (X y) F → a ∈ F → b ∈ F → pm g '' F = F
  G4 : ∀ y, ∃ a b, Edge0 (X y) V0 a b ∧ ∀ g, pm g '' {a, b} = {a, b} → g = 1

section

variable {D : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ]

/-- the points of the hyperplane "first coordinate = 1" -/
noncomputable def pt (x : V → EV (D + 2)) (a : V) : Fin (D + 1) → ℝ := (x a 0)⁻¹ • Fin.tail (x a)

theorem pt_ch {x : V → EV (D + 2)} (p0 : ∀ a, 0 < x a 0) (a : V) : chE (D + 1) (1, pt x a) = (x a 0)⁻¹ • x a := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · show (1 : ℝ) = (x a 0)⁻¹ * x a 0; rw [inv_mul_cancel₀ (p0 a).ne']
  · rfl

theorem pt_cht {x : V → EV (D + 2)} (p0 : ∀ a, 0 < x a 0) : PT4.Du.Cht x (pt x) := ⟨chE (D + 1), fun a => (x a 0)⁻¹, fun a => ⟨inv_pos.2 (p0 a), pt_ch p0 a⟩⟩

variable {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop}

theorem edge_iff (P : Pol x l) (p0 : ∀ a, 0 < x a 0) (tab : ∀ f a, l f ⬝ᵥ x a = 0 ↔ T f a) (a b : V) :
    IsFace (pt x) {a, b} ↔ ∀ u, (∀ f, T f a → T f b → T f u) → u = a ∨ u = b := by
  classical
  rw [(pt_cht p0).face]
  constructor
  · rintro ⟨z, z0, hz⟩ u hu
    obtain ⟨c, -, -, h⟩ := P.dc.val z z0
    have ma : z ⬝ᵥ x a = 0 := (Set.ext_iff.1 hz a).1 (Or.inl rfl)
    have mb : z ⬝ᵥ x b = 0 := (Set.ext_iff.1 hz b).1 (Or.inr rfl)
    exact (Set.ext_iff.1 hz u).2 ((h u).2 fun f hf => (tab f u).2 (hu f ((tab f a).1 ((h a).1 ma f hf)) ((tab f b).1 ((h b).1 mb f hf))))
  · intro h
    let z : EV (D + 2) := ∑ f, if T f a ∧ T f b then l f else 0
    have zv : ∀ u, z ⬝ᵥ x u = ∑ f, if T f a ∧ T f b then l f ⬝ᵥ x u else 0 := fun u => by
      simp only [z, sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]
    have nn : ∀ u, ∀ f ∈ (Finset.univ : Finset Φ), 0 ≤ if T f a ∧ T f b then l f ⬝ᵥ x u else 0 := fun u f _ => by split_ifs; exacts [P.nn f u, le_rfl]
    refine ⟨z, fun u => by rw [zv]; exact Finset.sum_nonneg (nn u), ?_⟩
    ext u
    show (u = a ∨ u = b) ↔ z ⬝ᵥ x u = 0
    rw [zv, Finset.sum_eq_zero_iff_of_nonneg (nn u)]
    constructor
    · intro k f _
      split_ifs with q
      · rcases k with rfl | rfl
        exacts [(tab f _).2 q.1, (tab f _).2 q.2]
      · rfl
    · intro k
      refine h u fun f f1 f2 => ?_
      have := k f (Finset.mem_univ f)
      rw [ite_eq_left (show T f a ∧ T f b from ⟨f1, f2⟩)] at this
      exact (tab f u).1 this

theorem facet_iff (P : Pol x l) (p0 : ∀ a, 0 < x a 0) (tab : ∀ f a, l f ⬝ᵥ x a = 0 ↔ T f a) (F : Set V) : IsFacet (pt x) F ↔ ∃ f, F = {a | T f a} := by
  refine (P.dc.facets (pt_cht p0) F).trans (exists_congr fun f => ?_)
  have : {i | l f ⬝ᵥ x i = 0} = {a | T f a} := Set.ext fun a => tab f a
  rw [this]; exact eq_comm

end

section

variable {D : ℕ} {G A Q Φ : Type} [Group G] [Fintype G] [Fintype A] [Fintype Q] [Fintype Φ] [MulAction G A] [MulAction G Φ]

/-- the action on the names -/
def avH : G →* Equiv.Perm (A ⊕ (G × Q)) :=
  @MulAction.toPermHom G (A ⊕ (G × Q)) _
    { smul := av
      one_smul := by
        rintro (a | ⟨g, q⟩)
        · exact congrArg Sum.inl (one_smul G a)
        · exact congrArg Sum.inr (Prod.ext (one_mul g) rfl)
      mul_smul := by
        rintro g h (a | ⟨k, q⟩)
        · exact congrArg Sum.inl (mul_smul g h a)
        · exact congrArg Sum.inr (Prod.ext (mul_assoc g h k) rfl) }

/--
FROM A TABLE TO A G-CARRIER. Input: for each y in S a polytope given by its vertex vectors x y and its facet forms l y, with one table Z of incidences that does not depend on y; the vertices are A (ordinary) and G × Q (special); G acts on the names, g(h,q) = (gh,q). If each special vertex lies on D+1 facets, the graph of the special edges is connected, the forms at an ordinary vertex that also contain a special vertex have the vertex as their only common zero, the vertices move with the group, and each element that turns a special edge is a reflection, is an involution and keeps the facets at this edge, then the polytopes form a G-carrier with V0 = G × Q.
HAND PROOF. The facets are the zero sets of the forms, and {a,b} is an edge if and only if each vertex that lies on all facets through a and b is a or b. So (P1), (P2) are the hypotheses, (P3) is the statement that a set of forms on a space of dimension D+2 with a line as common zero set has rank D+1. (G1): g(h,q) = (h,q) gives g = 1. (G2): let g take the edge {a,b} to the edge {a,c}, b ≠ c. If ga = a, then g = 1 and b = c. If ga = c, then g turns the edge {a,c}, so g² = 1 and gc = a; and gb = a, so b = c. (G3) is the hypothesis. (G4): Q has two elements and the graph is connected, so some edge joins vertices (h,q), (h',q') with q ≠ q'; no g exchanges them.
-/
theorem carrier_of [Nontrivial Q] (ρ : G →* (Ed (D + 1) ≃ₗᵢ[ℝ] Ed (D + 1))) (Al : G →* ((Fin (D + 1) → ℝ) ≃ₗ[ℝ] (Fin (D + 1) → ℝ))) (hA : ∀ g z, ρ g (pE z) = pE (Al g z))
    {ν : Type} {S : Set (ν → ℝ)} [MulAction G S] {x : S → A ⊕ (G × Q) → EV (D + 2)} {l : S → Φ → EV (D + 2)} {Z : Φ → A ⊕ (G × Q) → Prop}
    (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ Z f v) (xr : ∀ v a, Reg (Subtype.val : S → ν → ℝ) fun y => pt (x y) v a)
    (P1 : ∀ g, Nat.card {f // Z f (.inr g)} = D + 1) (P2 : ∀ g g', Relation.ReflTransGen (Edg Z) g g')
    (P3 : ∀ y a z, (∀ f, Z f (.inl a) → (∃ g, Z f (.inr g)) → l y f ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • x y (.inl a))
    (act : GAct Z) (xg : ∀ g y v, x (g • y) (av g v) = TA Al g (x y v)) (p0 : ∀ y v, 0 < x y v 0)
    (mir : ∀ g v, Edg Z v (sh g v) → IsMirror (ρ g) ∧ g * g = 1 ∧ ∀ f, Z f (.inr v) → Z f (.inr (sh g v)) → g • f = f) :
    GCarrier ρ S (avH : G →* Equiv.Perm (A ⊕ (G × Q))) (fun y => pt (x y)) (Set.range Sum.inr) := by
  classical
  have ed : ∀ y a b, Edge0 (pt (x y)) (Set.range Sum.inr) a b ↔ ∃ v w, a = .inr v ∧ b = .inr w ∧ Edg Z v w := fun y a b => by
    constructor
    · rintro ⟨⟨v, rfl⟩, ⟨w, rfl⟩, h1, h2⟩
      exact ⟨v, w, rfl, rfl, fun h => h1 (congrArg _ h), (edge_iff (P y) (p0 y) (tab y) _ _).1 h2⟩
    · rintro ⟨v, w, rfl, rfl, h1, h2⟩
      exact ⟨⟨v, rfl⟩, ⟨w, rfl⟩, fun h => h1 (Sum.inr.inj h), (edge_iff (P y) (p0 y) (tab y) _ _).2 h2⟩
  have fr : ∀ {g : G} {v : G × Q}, av (A := A) g (.inr v) = .inr v → g = 1 := fun h => PT4.Gf.sh_free (Sum.inr.inj h)
  have im : ∀ (g : G) (a b : A ⊕ (G × Q)), (avH g : Equiv.Perm (A ⊕ (G × Q))) '' {a, b} = {av g a, av g b} := fun g a b => by rw [Set.image_pair]; rfl
  -- an element that moves an end of an edge to the other end of an edge at this end
  have turn : ∀ {g : G} {v w : G × Q}, Edg Z v w → sh g v = w → sh g w = v := fun {g v w} e h => by
    subst h
    have := (mir g v e).2.1
    exact Prod.ext (by show g * (g * v.1) = v.1; rw [← mul_assoc, this, one_mul]) rfl
  refine ⟨fun y => (P y).dc.poly (pt_cht (p0 y)), xr, fun y y' Z' => ?_, fun g y a => ?_, ?_, fun y => ?_, fun y => ?_, fun y a ha => ?_, ?_, ?_, ?_, fun y => ?_⟩
  · rw [Equiv.coe_refl, Set.image_id, (pt_cht (p0 y)).face, (pt_cht (p0 y')).face]
    have e : ∀ f i, l y' f ⬝ᵥ x y' i = 0 ↔ l y f ⬝ᵥ x y i = 0 := fun f i => (tab y' f i).trans (tab y f i).symm
    exact ⟨(P y).dc.same (P y').dc e Z', (P y').dc.same (P y).dc (fun f i => (e f i).symm) Z'⟩
  · rw [hA]; congr 1
    show (x (g • y) (av g a) 0)⁻¹ • Fin.tail (x (g • y) (av g a)) = Al g ((x y a 0)⁻¹ • Fin.tail (x y a))
    rw [xg, map_smul]; rfl
  · rintro g _ ⟨v, rfl⟩; exact ⟨sh g v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    refine Eq.trans ?_ (P1 v)
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.ofBijective (fun f : {f // Z f (.inr v)} => (⟨{a | Z f.1 a}, (facet_iff (P y) (p0 y) (tab y) _).2 ⟨f.1, rfl⟩, f.2⟩ : {F | IsFacet (pt (x y)) F ∧ (.inr v : A ⊕ (G × Q)) ∈ F})) ⟨fun f f' h => ?_, ?_⟩)).symm
    · have h1 : {a | Z f.1 a} = {a | Z f'.1 a} := congrArg Subtype.val h
      refine Subtype.ext ((P y).dc.zinj fun i hi => ?_).symm
      rw [tab] at hi ⊢; exact (Set.ext_iff.1 h1 i).1 hi
    · rintro ⟨F, h1, h2⟩
      obtain ⟨f, rfl⟩ := (facet_iff (P y) (p0 y) (tab y) _).1 h1
      exact ⟨⟨f, h2⟩, rfl⟩
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact Relation.ReflTransGen.lift Sum.inr (fun a b h => (ed y _ _).2 ⟨a, b, rfl, rfl, h⟩) _ _ (P2 v w)
  · obtain ⟨a, rfl⟩ : ∃ a', a = .inl a' := by rcases a with a | v; exacts [⟨a, rfl⟩, absurd ⟨v, rfl⟩ ha]
    set W := Submodule.span ℝ (Forms0 (pt (x y)) (Set.range Sum.inr) (.inl a : A ⊕ (G × Q)))
    have key : W.dualCoannihilator = Submodule.span ℝ {((1, pt (x y) (.inl a)) : Eh (D + 1))} := by
      refine le_antisymm (fun p hp => ?_) ?_
      · rw [Submodule.mem_dualCoannihilator] at hp
        obtain ⟨c, hc⟩ := P3 y a (chE (D + 1) p) fun f h1 ⟨v, h2⟩ => by
          let φ : Dual ℝ (Eh (D + 1)) := PT4.Du.fr (l y f) ∘ₗ (chE (D + 1)).toLinearMap
          have hφ : ∀ q, φ q = l y f ⬝ᵥ chE (D + 1) q := fun q => rfl
          refine hp φ (Submodule.subset_span ⟨{b | Z f b}, (facet_iff (P y) (p0 y) (tab y) _).2 ⟨f, rfl⟩, h1, ⟨.inr v, h2, v, rfl⟩, fun b => ?_⟩)
          rw [hφ, pt_ch (p0 y), dotProduct_smul, smul_eq_mul]
          exact ⟨mul_nonneg (inv_pos.2 (p0 y b)).le ((P y).nn f b), by rw [mul_eq_zero, or_iff_right (inv_pos.2 (p0 y b)).ne']; exact tab y f b⟩
        refine Submodule.mem_span_singleton.2 ⟨c * x y (.inl a) 0, (chE (D + 1)).injective ?_⟩
        rw [map_smul, pt_ch (p0 y), smul_smul, mul_assoc, mul_inv_cancel₀ (p0 y _).ne', mul_one, hc]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_dualCoannihilator]
        intro φ hφ
        induction hφ using Submodule.span_induction with
        | mem φ h => obtain ⟨F, -, h1, -, h2⟩ := h; exact (h2 _).2.2 h1
        | zero => rfl
        | add φ ψ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
        | smul c φ _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [key, finrank_span_singleton (fun h => one_ne_zero (congrArg Prod.fst h)), PT4Fin.finrank_Eh] at h1
    omega
  · rintro g _ ⟨v, rfl⟩ h; exact fr h
  · intro y a b c h1 h2 bc g h
    obtain ⟨v, w, rfl, rfl, e1⟩ := (ed y _ _).1 h1
    obtain ⟨v', u, hv, rfl, e2⟩ := (ed y _ _).1 h2
    obtain rfl := Sum.inr.inj hv
    rw [im] at h
    have ma : (.inr (sh g v) : A ⊕ (G × Q)) ∈ ({.inr v, .inr u} : Set (A ⊕ (G × Q))) := h ▸ Or.inl rfl
    have mb : (.inr (sh g w) : A ⊕ (G × Q)) ∈ ({.inr v, .inr u} : Set (A ⊕ (G × Q))) := h ▸ Or.inr rfl
    rcases ma with q | q
    · have g1 := fr (g := g) (v := v) q; subst g1
      have e : sh (1 : G) w = w := Prod.ext (one_mul _) rfl
      rw [e] at mb
      rcases mb with q | q
      exacts [e1.1 (Sum.inr.inj q).symm, bc q]
    · have t := turn e2 (Sum.inr.inj q)
      rcases mb with r | r
      · refine bc (congrArg Sum.inr (PT4.Gf.sh_inj g ?_))
        rw [Sum.inr.inj r, t]
      · exact e1.1 (PT4.Gf.sh_inj g (by rw [Sum.inr.inj q, Sum.inr.inj r]))
  · intro y a b h1 g g1 h
    obtain ⟨v, w, rfl, rfl, e1⟩ := (ed y _ _).1 h1
    rw [im] at h
    have ma : (.inr (sh g v) : A ⊕ (G × Q)) ∈ ({.inr v, .inr w} : Set (A ⊕ (G × Q))) := h ▸ Or.inl rfl
    rcases ma with q | q
    · exact absurd (fr (g := g) (v := v) q) g1
    · obtain rfl : sh g v = w := Sum.inr.inj q
      obtain ⟨m1, -, m2⟩ := mir g v e1
      refine ⟨m1, fun F hF fa fb => ?_⟩
      obtain ⟨f, rfl⟩ := (facet_iff (P y) (p0 y) (tab y) _).1 hF
      have k := m2 f fa fb
      ext u; constructor
      · rintro ⟨u, hu, rfl⟩
        have := (act.zg g f u).2 hu; rw [k] at this; exact this
      · intro hu
        refine ⟨(avH g : Equiv.Perm (A ⊕ (G × Q))).symm u, ?_, Equiv.apply_symm_apply _ _⟩
        refine (act.zg g f _).1 ?_
        rw [k]; show Z f ((avH g : Equiv.Perm (A ⊕ (G × Q))) _); rw [Equiv.apply_symm_apply]; exact hu
  · obtain ⟨q1, q2, hq⟩ := exists_pair_ne Q
    obtain ⟨v, w, e, ne⟩ : ∃ v w, Edg Z v w ∧ v.2 ≠ w.2 := by
      by_contra hc
      push Not at hc
      have : ∀ w, Relation.ReflTransGen (Edg Z) ((1 : G), q1) w → w.2 = q1 := fun w hw => by
        induction hw with
        | refl => rfl
        | tail _ h ih => rw [← hc _ _ h]; exact ih
      exact hq (this (1, q2) (P2 _ _)).symm
    refine ⟨.inr v, .inr w, (ed y _ _).2 ⟨v, w, rfl, rfl, e⟩, fun g h => ?_⟩
    rw [im] at h
    have ma : (.inr (sh g v) : A ⊕ (G × Q)) ∈ ({.inr v, .inr w} : Set (A ⊕ (G × Q))) := h ▸ Or.inl rfl
    rcases ma with q | q
    · exact fr q
    · exact absurd (congrArg Prod.snd (Sum.inr.inj q)) ne

end

end PL.N1

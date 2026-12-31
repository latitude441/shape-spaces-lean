/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutEdges

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: every real

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2

open Module Matrix

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (hom Eh IsFacet isFacet_iff face_vertex finrank_Eh)

open scoped Classical

/-! ### 1. Cones over polytopes, hosts -/
/-- the cone over a polytope in `E`, with the vertex vectors `x a` and with exactly the facets given by the forms `f φ` -/
structure ConeOver {E U Φ : Type} [AddCommGroup E] [Module ℝ E] [Fintype U] (x : U → E) (f : Φ → Dual ℝ E) : Prop where
  nonneg : ∀ φ a, 0 ≤ f φ (x a)
  pointed : ∃ l : Dual ℝ E, ∀ a, 0 < l (x a)
  span : Submodule.span ℝ (Set.range x) = ⊤
  cone : ∀ z, (∀ φ, 0 ≤ f φ z) → ∃ c : U → ℝ, (∀ a, 0 ≤ c a) ∧ z = ∑ a, c a • x a
  vertex : ∀ a, ∃ l : Dual ℝ E, l (x a) = 0 ∧ ∀ b, b ≠ a → 0 < l (x b)
  facet : ∀ φ, f φ ≠ 0 ∧ ∀ l : Dual ℝ E, (∀ a, f φ (x a) = 0 → l (x a) = 0) → ∃ c : ℝ, l = c • f φ
  distinct : ∀ φ ψ, φ ≠ ψ → ∀ c : ℝ, f ψ ≠ c • f φ

/-- HOSTS for the family of stars `(h_y; (p_{i,y}))`, `y ∈ S`, and the number `N`: (H1)-(H3) of Section "What we use from the companion paper". `U`: the names of the vertices,
`K`: the names of the further facets `q_k`, `inc`: which vertex lies on which facet (`none` is the facet `-h`) -/
structure Hosts {m n : ℕ} (S : Set (Fin n → ℝ)) {I : Type} (h : S → Dual ℝ (Eh (m + 1))) (p : I → S → Dual ℝ (Eh (m + 1))) (N : ℕ) where
  U : Type
  [fU : Fintype U]
  K : Type
  [fK : Fintype K]
  R : S → U → Eh (m + 1)
  q : S → K → Dual ℝ (Eh (m + 1))
  inc : Option I ⊕ K → U → Prop
  many : N ≤ Fintype.card U
  cone : ∀ y, ConeOver (R y) (Sum.elim (fun o : Option I => o.elim (-h y) fun i => p i y) (q y))
  table : ∀ y f a, (Sum.elim (fun o : Option I => o.elim (-h y) fun i => p i y) (q y) : Option I ⊕ K → Dual ℝ (Eh (m + 1))) f (R y a) = 0 ↔ inc f a
  reg : ∃ c : S → U → ℝ, (∀ y a, 0 < c y a) ∧ ∀ a, (PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => (c y a • R y a).1) ∧ ∀ k, PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => (c y a • R y a).2 k
  H2q : ∀ y k z, h y z = 0 → (∀ i, 0 ≤ p i y z) → 0 ≤ q y k z
  H2v : ∀ y a a', h y (R y a) = 0 → (∀ i, p i y (R y a) = 0 → p i y (R y a') = 0) → a' = a
  H3 : ∀ (w : U → Eh (m + 1)) (t : K → Dual ℝ (Eh (m + 1))), (∀ k a, 0 ≤ t k (w a) ∧ (t k (w a) = 0 ↔ inc (.inr k) a)) →
    ∃ (y : S) (Ψ : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1)), ∀ a, ∃ c : ℝ, 0 < c ∧ Ψ (R y a) = c • w a

attribute [instance] Hosts.fU Hosts.fK

variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]

variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}

/-! ### 2. The forms at a vertex and the glued polytopes -/
/-- the names of the facet forms and of the cuts: a set `Z` of names (a facet of `X_y`), or an edge `l` and the name `r` of a slope (the cut `E^r_l`) -/
abbrev FN (D : CutData G X V0) : Type := Set V ⊕ (Σ l : Sym2 V, Idx n (turn G (D.rep l)))

/-- `I_u`: the `d` facet forms at `u` and all `E^r_l` with `u ∈ l` -/
def IN (D : CutData G X V0) (u : V) : Set (FN D) := {p | match p with
  | .inl Z => Fc X Z ∧ u ∈ Z
  | .inr q => u ∈ q.1 ∧ ∃ v w, Eg X V0 v w ∧ q.1 = s(v, w)}

/-- the form with the name `p` at the point `y` -/
noncomputable def fm (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) : FN D → S → Dual ℝ (Eh (m + 1))
  | .inl Z, y => HF (X y) Z
  | .inr q, y => D.Ec ρ q.1 q.2 y

/-- `h_u[y] = Σ_{H ∋ u} H[y] - ε(y) ω` -/
noncomputable def hv (D : CutData G X V0) (ω : ℕ) (u : V) (y : S) : Dual ℝ (Eh (m + 1)) :=
  (∑ Z : Set V, if Fc X Z ∧ u ∈ Z then HF (X y) Z else 0) - (D.ep y * ω) • LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)

/-- one vertex `base o` in each orbit `o` of `V₀`, and hosts for the family `σ_v`, `v = base o` -/
structure HostSys (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω N : ℕ) where
  O : Type
  [fO : Fintype O]
  base : O → V
  base_mem : ∀ o, base o ∈ V0
  orb : ∀ u ∈ V0, ∃ (g : G) (o : O), g • base o = u
  orb_uniq : ∀ (g : G) o o', g • base o = base o' → o = o'
  host : ∀ o, Hosts S (hv D ω (base o)) (fun (p : IN D (base o)) y => fm ρ D p.1 y) N

attribute [instance] HostSys.fO

variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}

/-- the names of the vertices of `P_y`: the vertices of `X_y` outside `V₀`, and the names `(gv, a)` with a vertex `a` of the host at `v = base o` -/
abbrev Nm (H : HostSys ρ D ω N) : Type := {a : V // a ∉ V0} ⊕ (G × Σ o : H.O, (H.host o).U)

/-- the vertex vectors: `(X_y)_a`, and those of `R_{gv}[y] = g R_v[g⁻¹y]` -/
noncomputable def vec (H : HostSys ρ D ω N) (y : S) : Nm H → Eh (m + 1)
  | .inl a => hom (X y) a.1
  | .inr q => ac (ρ q.1).1 ((H.host q.2.1).R (q.1⁻¹ • y) q.2.2)

/-- the facet `q_k = 0` of the host at `g v`, `v = base o` -/
def FQ (H : HostSys ρ D ω N) (g : G) (o : H.O) (k : (H.host o).K) : Set (Nm H) := {i | ∃ a, i = .inr (g, ⟨o, a⟩) ∧ (H.host o).inc (.inr k) a}

/-- the facet `M_p`: the vertices of `R_u[y]` on `p = 0` for each `u` with `p ∈ I_u`, and, if `p` is the form of the facet `Z` of `X_y`, the vertices in `Z` outside `V₀` -/
def FM (H : HostSys ρ D ω N) (p : FN D) (y : S) : Set (Nm H) := {i | match i with
  | .inl a => ∃ Z, p = .inl Z ∧ a.1 ∈ Z
  | .inr q => p ∈ IN D (q.1 • H.base q.2.1) ∧ fm ρ D p y (vec H y (.inr q)) = 0}

/-- THE GLUED POLYTOPES `P_y` of (eq:P): their vertices (up to positive factors the vectors `vec`) and the table of their facets, as it stands in Section "The polytopes";
the paper takes this table from [MF, Step 4.h] -/
structure Glued [Fintype G] (H : HostSys ρ D ω N) where
  P : S → Nm H → Fin (m + 1) → ℝ
  P_vec : ∀ y i, ∃ c : ℝ, 0 < c ∧ vec H y i = c • hom (P y) i
  poly : ∀ y, IsPolytope (P y)
  reg : ∀ i k, PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => P y i k
  facets : ∀ y F, IsFacet (P y) F ↔ (∃ g o k, F = FQ H g o k) ∨ (∃ u ∈ V0, ∃ p ∈ IN D u, F = FM H p y) ∨ ∃ Z, Fc X Z ∧ Z ∩ V0 = ∅ ∧ F = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}

/-! ### 3. Equivariance of the forms at the vertices -/
theorem fm_smul (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (g : G) (u : V) (p : FN D) (hp : p ∈ IN D (g • u)) :
    ∃ p' ∈ IN D u, ∀ y z, fm ρ D p (g • y) (ac (ρ g).1 z) = fm ρ D p' y z := by
  rcases p with Z | ⟨l, r⟩
  · obtain ⟨h1, h2⟩ := hp
    have e : (g • ·) '' ((g⁻¹ • ·) '' Z) = Z := by rw [Set.image_image]; simp
    refine ⟨.inl ((g⁻¹ • ·) '' Z), ⟨fc_smul C g⁻¹ h1, ⟨_, h2, inv_smul_smul g u⟩⟩, fun y z => ?_⟩
    have := HF_smul C g y ((g⁻¹ • ·) '' Z) z
    rw [e] at this; exact this
  · obtain ⟨h1, v, w, e, h2⟩ := hp
    dsimp only at h1 h2
    obtain ⟨v, rfl⟩ : ∃ v', g • v' = v := ⟨g⁻¹ • v, smul_inv_smul g v⟩
    obtain ⟨w, rfl⟩ : ∃ w', g • w' = w := ⟨g⁻¹ • w, smul_inv_smul g w⟩
    subst h2
    have e' : Eg X V0 v w := by have := eg_smul C g⁻¹ e; rwa [inv_smul_smul, inv_smul_smul] at this
    have o := D.orbit v w e' g
    let r' : Idx n (turn G (D.rep s(v, w))) := cast (by rw [o]) r
    refine ⟨.inr ⟨s(v, w), r'⟩, ⟨?_, v, w, e', rfl⟩, fun y z => (cuts_well_defined C hn D).2 v w e' g r r' (cast_heq _ _).symm y z⟩
    rcases Sym2.mem_iff.1 h1 with q | q
    · rw [smul_left_cancel g q]; exact Sym2.mem_mk_left _ _
    · rw [smul_left_cancel g q]; exact Sym2.mem_mk_right _ _

/-- the form `p ∈ I_{gv}` at `y` is a form of the host at `v`, at the point `g⁻¹y` -/
theorem fm_base (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (H : HostSys ρ D ω N) (g : G) (o : H.O) (p : FN D) (hp : p ∈ IN D (g • H.base o)) :
    ∃ p' : IN D (H.base o), ∀ y z, fm ρ D p y (ac (ρ g).1 z) = fm ρ D p'.1 (g⁻¹ • y) z := by
  obtain ⟨p', h1, h2⟩ := fm_smul C hn g _ p hp
  exact ⟨⟨p', h1⟩, fun y z => by rw [← h2, smul_inv_smul]⟩

/-- the action of `g` on `E` as a linear bijection -/
noncomputable def acE (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (g : G) : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1) :=
  LinearEquiv.ofLinear (ac (ρ g).1) (ac (ρ g⁻¹).1) (LinearMap.ext fun z => by show ac _ (ac _ z) = z; rw [ac_mul, mul_inv_cancel, ac_one])
    (LinearMap.ext fun z => by show ac _ (ac _ z) = z; rw [ac_mul, inv_mul_cancel, ac_one])

section

variable [Fintype G] (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {H : HostSys ρ D ω N} (P : Glued H)

include C hn

/-- the sets `M_p` do not depend on `y` -/
theorem FM_const (p : FN D) (y y' : S) : FM H p y = FM H p y' := by
  ext i
  rcases i with a | ⟨g, o, a⟩
  · exact Iff.rfl
  · refine and_congr_right fun hp => ?_
    obtain ⟨p', h⟩ := fm_base C hn H g o p hp
    have k : ∀ y, fm ρ D p y (vec H y (.inr (g, ⟨o, a⟩))) = 0 ↔ (H.host o).inc (.inl (some p')) a := fun y => by
      show fm ρ D p y (ac (ρ g).1 _) = 0 ↔ _
      rw [h]; exact (H.host o).table (g⁻¹ • y) (.inl (some p')) a
    rw [k, k]

theorem facets_const (y y' : S) (F : Set (Nm H)) : IsFacet (P.P y) F ↔ IsFacet (P.P y') F := by
  rw [P.facets, P.facets]
  simp only [FM_const C hn _ y y']

/-- all `P_y` are realizations of one polytope -/
theorem P_comb (y y' : S) : IsCombIso (P.P y) (P.P y') (Equiv.refl _) := by
  have half : ∀ y y' Z, IsFace (P.P y) Z → IsFace (P.P y') Z := fun y y' Z h => by
    have hz := (PT4.GConv.isFace_vf _ _).1 h
    refine (PT4.GConv.isFace_vf _ _).2 ⟨∑ F : Set (Nm H), if IsFacet (P.P y') F ∧ Z ⊆ F then HF (P.P y') F else 0, fun i hi => ?_, fun i hi => ?_⟩
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun F _ => ?_
      split_ifs with q; exacts [(HF_form (P.poly y') q.1).1 i (q.2 hi), rfl]
    · obtain ⟨F, F1, F2⟩ := PT4.GConv.fac_sep _ Z hz i hi
      rw [LinearMap.sum_apply]
      refine Finset.sum_pos' (fun F _ => ?_) ⟨F.1, Finset.mem_univ _, ?_⟩
      · split_ifs with q; exacts [HF_nonneg (P.poly y') q.1 i, le_rfl]
      · have fF : IsFacet (P.P y') F.1 := (facets_const C hn P y y' _).1 F.2
        rw [ite_eq_left ⟨fF, F1⟩]; exact (HF_form (P.poly y') fF).2 i F2
  intro Z
  rw [Equiv.coe_refl, Set.image_id]
  exact ⟨half y y' Z, half y' y Z⟩

/-! ### 4. Every realization is some `P_y` -/
omit C hn in
theorem comb_face {W : Type} {d : ℕ} {v w : W → Fin d → ℝ} (h : IsCombIso v w (Equiv.refl _)) (Z : Set W) : IsFace v Z ↔ IsFace w Z := by
  have := h Z; rwa [Equiv.coe_refl, Set.image_id] at this

omit C hn in
theorem comb_facet {W : Type} {d : ℕ} {v w : W → Fin d → ℝ} (h : IsCombIso v w (Equiv.refl _)) {Z : Set W} (hZ : IsFacet v Z) : IsFacet w Z :=
  ⟨(comb_face h Z).1 hZ.1, hZ.2.1, fun Z' a b => hZ.2.2 Z' ((comb_face h Z').2 a) b⟩

omit C hn in
theorem hom_inj {W : Type} {d : ℕ} {w : W → Fin d → ℝ} (hw : IsPolytope w) {i j : W} {c c' : ℝ} (c0 : 0 < c) (h : c • hom w i = c' • hom w j) : i = j := by
  have h1 : c * 1 = c' * 1 := congrArg Prod.fst h
  have h2 : c • w i = c' • w j := congrArg Prod.snd h
  rw [mul_one, mul_one] at h1
  rw [← h1] at h2
  exact hw.2.injective (smul_right_injective _ c0.ne' h2)

/-- what a linear bijection `Ψ` says that carries the host at `u = g v`, at the point `y`, to the vertices of `w` -/
def At (w : Nm H → Fin (m + 1) → ℝ) (g : G) (o : H.O) (y : S) (Ψ : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1)) : Prop := ∀ a, ∃ c : ℝ, 0 < c ∧ Ψ (vec H y (.inr (g, ⟨o, a⟩))) = c • hom w (.inr (g, ⟨o, a⟩))

variable {w : Nm H → Fin (m + 1) → ℝ} (hw : IsPolytope w) (hc : ∀ y, IsCombIso (P.P y) w (Equiv.refl _))

include hw hc

omit hn C in
/-- AT EACH VERTEX, first part: (H3) -/
theorem at_ex [Nonempty S] (g : G) (o : H.O) : ∃ y Ψ, At w g o y Ψ := by
  obtain ⟨y0⟩ : Nonempty S := inferInstance
  have fq : ∀ k, IsFacet w (FQ H g o k) := fun k => comb_facet (hc y0) ((P.facets y0 _).2 (Or.inl ⟨g, o, k, rfl⟩))
  have mem : ∀ k a, (.inr (g, ⟨o, a⟩) : Nm H) ∈ FQ H g o k ↔ (H.host o).inc (.inr k) a := fun k a => by
    constructor
    · rintro ⟨a', h1, h2⟩
      obtain rfl : a = a' := by simpa using h1
      exact h2
    · exact fun h => ⟨a, rfl, h⟩
  obtain ⟨y, Ψ, h⟩ := (H.host o).H3 (fun a => hom w (.inr (g, ⟨o, a⟩))) (fun k => HF w (FQ H g o k)) fun k a => by
    refine ⟨HF_nonneg hw (fq k) _, ?_⟩
    rw [← mem]
    refine ⟨fun h => ?_, (HF_form hw (fq k)).1 _⟩
    by_contra q; exact ((HF_form hw (fq k)).2 _ q).ne' h
  refine ⟨g • y, (acE ρ g).symm.trans Ψ, fun a => ?_⟩
  obtain ⟨c, c0, h⟩ := h a
  refine ⟨c, c0, ?_⟩
  show Ψ (ac (ρ g⁻¹).1 (ac (ρ g).1 ((H.host o).R (g⁻¹ • g • y) a))) = _
  rw [ac_mul, inv_mul_cancel, ac_one, inv_smul_smul]; exact h

/-- AT EACH VERTEX, second part, (eq:Mp): `M_p^* ∘ Ψ ≈ p[y]` for `p ∈ I_u` -/
theorem at_form {g : G} {o : H.O} {y : S} {Ψ : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1)} (h : At w g o y Ψ) (p : FN D) (hp : p ∈ IN D (g • H.base o)) :
    IsFacet w (FM H p y) ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, HF w (FM H p y) (Ψ z) = c * fm ρ D p y z := by
  have fF : IsFacet w (FM H p y) := comb_facet (hc y) ((P.facets y _).2 (Or.inr (Or.inl ⟨_, C.inv0 g _ (H.base_mem o), p, hp, rfl⟩)))
  refine ⟨fF, ?_⟩
  obtain ⟨p', hp'⟩ := fm_base C hn H g o p hp
  have co := (H.host o).cone (g⁻¹ • y)
  let φ : Dual ℝ (Eh (m + 1)) := HF w (FM H p y) ∘ₗ Ψ.toLinearMap ∘ₗ ac (ρ g).1
  have mem : ∀ a, (.inr (g, ⟨o, a⟩) : Nm H) ∈ FM H p y ↔ fm ρ D p'.1 (g⁻¹ • y) ((H.host o).R (g⁻¹ • y) a) = 0 := fun a => by
    rw [← hp']; exact and_iff_right hp
  have val : ∀ a, ∃ c : ℝ, 0 < c ∧ φ ((H.host o).R (g⁻¹ • y) a) = c * HF w (FM H p y) (hom w (.inr (g, ⟨o, a⟩))) := fun a => by
    obtain ⟨c, c0, hh⟩ := h a
    refine ⟨c, c0, ?_⟩
    show HF w (FM H p y) (Ψ (vec H y (.inr (g, ⟨o, a⟩)))) = _
    rw [hh, map_smul, smul_eq_mul]
  obtain ⟨n0, u0⟩ := co.facet (.inl (some p'))
  obtain ⟨c, hh⟩ := u0 φ fun a ha => by
    obtain ⟨c, -, e⟩ := val a
    rw [e, (HF_form hw fF).1 _ ((mem a).2 ha), mul_zero]
  have hh : ∀ z, φ z = c * fm ρ D p'.1 (g⁻¹ • y) z := fun z => LinearMap.congr_fun hh z
  obtain ⟨a, ha⟩ : ∃ a, fm ρ D p'.1 (g⁻¹ • y) ((H.host o).R (g⁻¹ • y) a) ≠ 0 := by
    by_contra q
    push Not at q
    exact n0 (LinearMap.ext_on_range co.span q)
  have pa : 0 < fm ρ D p'.1 (g⁻¹ • y) ((H.host o).R (g⁻¹ • y) a) := lt_of_le_of_ne (co.nonneg (.inl (some p')) a) (Ne.symm ha)
  refine ⟨c, ?_, fun z => ?_⟩
  · obtain ⟨c', c0, e⟩ := val a
    have := mul_pos c0 ((HF_form hw fF).2 _ fun q => ha ((mem a).1 q))
    rw [← e, hh] at this
    exact pos_of_mul_pos_left this pa.le
  · have := hh (ac (ρ g⁻¹).1 z)
    rw [← hp', ac_mul, mul_inv_cancel, ac_one] at this
    rw [← this]
    show _ = HF w _ (Ψ (ac (ρ g).1 (ac (ρ g⁻¹).1 z)))
    rw [ac_mul, mul_inv_cancel, ac_one]

/-- ALONG EACH EDGE: the hosts at the ends see the same point and the same frame -/
theorem at_edge (nf : NoFix ρ S) {g g' : G} {o o' : H.O} (e : Eg X V0 (g • H.base o) (g' • H.base o')) {y y' : S} {Ψ Ψ' : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1)} (h : At w g o y Ψ) (h' : At w g' o' y' Ψ') :
    y' = y ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, Ψ z = c • Ψ' z := by
  have both : ∀ p, p ∈ IN D (g • H.base o) → p ∈ IN D (g' • H.base o') → Ap (fm ρ D p y' ∘ₗ (Ψ.trans Ψ'.symm).toLinearMap) (fm ρ D p y) := fun p h1 h2 => by
    obtain ⟨-, c, c0, hc1⟩ := at_form C hn P hw hc h p h1
    obtain ⟨-, c', c0', hc2⟩ := at_form C hn P hw hc h' p h2
    refine ⟨c'⁻¹ * c, mul_pos (inv_pos.2 c0') c0, LinearMap.ext fun z => ?_⟩
    have k := hc2 (Ψ'.symm (Ψ z))
    rw [Ψ'.apply_symm_apply, FM_const C hn p y' y, hc1] at k
    show fm ρ D p y' (Ψ'.symm (Ψ z)) = c'⁻¹ * c * fm ρ D p y z
    rw [mul_assoc, k, inv_mul_cancel_left₀ c0'.ne']
  obtain ⟨k1, k2⟩ := edge_knows C nf hn D e y y' (Ψ.trans Ψ'.symm) (fun Z a b d => both (.inl Z) ⟨a, b⟩ ⟨a, d⟩)
    fun r => both (.inr ⟨_, r⟩) ⟨Sym2.mem_mk_left _ _, _, _, e, rfl⟩ ⟨Sym2.mem_mk_right _ _, _, _, e, rfl⟩
  have fin : ∀ c : ℝ, (∀ z, (Ψ.trans Ψ'.symm) z = c • z) → ∀ z, Ψ z = c • Ψ' z := fun c hh z => by
    have := congrArg Ψ' (hh z)
    rw [LinearEquiv.trans_apply, Ψ'.apply_symm_apply, map_smul] at this; exact this
  by_cases q : ∀ s : G, s(s • g • H.base o, s • g' • H.base o') = s(g • H.base o, g' • H.base o') → s = 1
  · obtain ⟨a, c, c0, hh⟩ := k1 q
    exact ⟨a, c, c0, fin c hh⟩
  · push Not at q
    obtain ⟨s, s2, s1⟩ := q
    rcases k2 s s1 s2 with ⟨a, c, c0, hh⟩ | ⟨a, c, c0, hh⟩
    · exact ⟨a, c, c0, fin c hh⟩
    · exfalso
      have m1 := (mirror C e s1 s2).1
      obtain rfl : o = o' := H.orb_uniq (g'⁻¹ * (s * g)) o o' (by rw [mul_smul, mul_smul, m1, inv_smul_smul])
      obtain rfl : s * g = g' := by
        have : g'⁻¹ * (s * g) = 1 := C.G1 _ (H.base_mem o) _ (by rw [mul_smul, mul_smul, m1, inv_smul_smul])
        exact (inv_mul_eq_one.1 this).symm
      subst a
      obtain ⟨a⟩ : Nonempty (H.host o).U := by
        by_contra q
        rw [not_nonempty_iff] at q
        have := ((H.host o).cone y).span
        rw [Set.range_eq_empty, Submodule.span_empty] at this
        have k := (Submodule.mem_bot ℝ).1 (this ▸ (Submodule.mem_top : ((1, 0) : Eh (m + 1)) ∈ ⊤))
        exact one_ne_zero (congrArg Prod.fst k)
      obtain ⟨c1, c10, e1⟩ := h a
      obtain ⟨c2, c20, e2⟩ := h' a
      have v2 : vec H (s • y) (.inr (s * g, ⟨o, a⟩)) = ac (ρ s).1 (vec H y (.inr (g, ⟨o, a⟩))) := by
        show ac (ρ (s * g)).1 ((H.host o).R ((s * g)⁻¹ • s • y) a) = ac (ρ s).1 (ac (ρ g).1 ((H.host o).R (g⁻¹ • y) a))
        rw [ac_mul, ← mul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]
      have k := congrArg Ψ' (hh (vec H y (.inr (g, ⟨o, a⟩))))
      rw [LinearEquiv.trans_apply, Ψ'.apply_symm_apply, map_smul, ← v2, e1, e2, smul_smul] at k
      have := hom_inj hw c10 k
      have : g = s * g := by simpa using this
      exact s1 (by simpa using this.symm)

/-- one point `y` and one frame for all vertices in `V₀` -/
theorem at_all [Nonempty S] (nf : NoFix ρ S) : ∃ y Ψ, ∀ g o, At w g o y Ψ := by
  obtain ⟨u0, u9, e, _⟩ := C.G4
  have u0m := e.1
  obtain ⟨g0, o0, rfl⟩ := H.orb u0 u0m
  obtain ⟨y, Ψ, h0⟩ := at_ex P hw hc g0 o0
  refine ⟨y, Ψ, ?_⟩
  have rep : ∀ g o g' o', g • H.base o = g' • H.base o' → g = g' ∧ o = o' := fun g o g' o' q => by
    obtain rfl := H.orb_uniq (g'⁻¹ * g) o o' (by rw [mul_smul, q, inv_smul_smul])
    exact ⟨(inv_mul_eq_one.1 (C.G1 _ (H.base_mem o) (g'⁻¹ * g) (by rw [mul_smul, q, inv_smul_smul]))).symm, rfl⟩
  have key : ∀ u, Relation.ReflTransGen (Eg X V0) (g0 • H.base o0) u → ∀ g o, g • H.base o = u → At w g o y Ψ := fun u p => by
    induction p with
    | refl => intro g o q; obtain ⟨rfl, rfl⟩ := rep _ _ _ _ q; exact h0
    | tail _ e ih =>
      rintro g o rfl
      obtain ⟨g1, o1, rfl⟩ := H.orb _ e.1
      obtain ⟨y', Ψ', h'⟩ := at_ex P hw hc g o
      obtain ⟨rfl, c, c0, hh⟩ := at_edge C hn P hw hc nf e (ih g1 o1 rfl) h'
      intro a
      obtain ⟨c', c0', e'⟩ := h' a
      exact ⟨c * c', mul_pos c0 c0', by rw [hh, e', smul_smul]⟩
  exact fun g o => key _ (C.P2 _ u0m _ (C.inv0 g _ (H.base_mem o))) g o rfl

/-- ALL VERTICES -/
theorem all_vertices [Nonempty S] (nf : NoFix ρ S) : ∃ y, IsProjIso (P.P y) w (Equiv.refl _) := by
  obtain ⟨y, Ψ, h⟩ := at_all C hn P hw hc nf
  refine ⟨y, Ψ, ?_⟩
  have all : ∀ i, ∃ c : ℝ, 0 < c ∧ Ψ (vec H y i) = c • hom w i := by
    rintro (a | ⟨g, o, a⟩)
    swap; · exact h g o a
    set z := Ψ.symm (hom w (.inl a)) with hz
    have zz : Ψ z = hom w (.inl a) := Ψ.apply_symm_apply _
    -- the forms of the facets through `a` that meet `V₀`
    have k1 : ∀ Z, Fc X Z → ∀ u ∈ V0, u ∈ Z → ∃ c : ℝ, 0 < c ∧ HF w (FM H (.inl Z) y) (hom w (.inl a)) = c * HF (X y) Z z ∧ IsFacet w (FM H (.inl Z) y) := fun Z hZ u hu uZ => by
      obtain ⟨g, o, rfl⟩ := H.orb u hu
      obtain ⟨fF, c, c0, hh⟩ := at_form C hn P hw hc (h g o) (.inl Z) ⟨hZ, uZ⟩
      exact ⟨c, c0, by rw [← zz, hh]; rfl, fF⟩
    have k2 : ∀ Z, (.inl a : Nm H) ∈ FM H (.inl Z) y ↔ a.1 ∈ Z := fun Z => by
      constructor
      · rintro ⟨Z', h1, h2⟩; rw [Sum.inl.inj h1]; exact h2
      · exact fun h => ⟨Z, rfl, h⟩
    -- `z` is a multiple of the vector of `a`, by (P3)
    let T : Submodule ℝ (Dual ℝ (Eh (m + 1))) := Submodule.span ℝ {φ | ∃ Z, IsFacet (X y) Z ∧ a.1 ∈ Z ∧ (∃ v ∈ V0, v ∈ Z) ∧ φ = HF (X y) Z}
    have rT : finrank ℝ T.dualCoannihilator = 1 := by
      have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq T
      have h2 : finrank ℝ T = m + 1 := C.P3 a.1 a.2 y
      rw [h2, finrank_Eh] at h1; omega
    have inT : ∀ x : Eh (m + 1), (∀ Z, Fc X Z → a.1 ∈ Z → (∃ v ∈ V0, v ∈ Z) → HF (X y) Z x = 0) → x ∈ T.dualCoannihilator := fun x hx => by
      rw [Submodule.mem_dualCoannihilator]
      intro φ hφ
      refine Submodule.span_induction (p := fun φ _ => φ x = 0) ?_ rfl (fun a b _ _ h1 h2 => by rw [LinearMap.add_apply, h1, h2, add_zero]) (fun c a _ h => by rw [LinearMap.smul_apply, h, smul_zero]) hφ
      rintro _ ⟨Z, h1, h2, h3, rfl⟩; exact hx Z (fac_const C h1) h2 h3
    have a0 : hom (X y) a.1 ≠ 0 := fun q => one_ne_zero (congrArg Prod.fst q)
    have za := inT z fun Z h1 h2 ⟨u, u1, u2⟩ => by
      obtain ⟨c, c0, e, fF⟩ := k1 Z h1 u u1 u2
      rw [(HF_form hw fF).1 _ ((k2 Z).2 h2)] at e
      exact (mul_eq_zero.1 e.symm).resolve_left c0.ne'
    have aa := inT (hom (X y) a.1) fun Z h1 h2 _ => (HF_form (C.poly y) (h1 y)).1 _ h2
    obtain ⟨t, ht⟩ : ∃ t : ℝ, z = t • hom (X y) a.1 := by
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, aa⟩ : T.dualCoannihilator) (fun q => a0 (congrArg Subtype.val q))).1 rT ⟨z, za⟩
      exact ⟨t, (congrArg Subtype.val ht).symm⟩
    -- the factor is positive
    obtain ⟨u, u9, e, _⟩ := C.G4
    have hu := e.1
    obtain ⟨Z, hZ, uZ, aZ⟩ : ∃ Z, Fc X Z ∧ u ∈ Z ∧ a.1 ∉ Z := by
      by_contra q
      push Not at q
      have := ker_face (C.poly y) (face_vertex (X y) (C.poly y).2 u) (hom (X y) a.1) fun Z h1 h2 => (HF_form (C.poly y) h1).1 _ (q Z (fac_const C h1) (h2 rfl))
      rw [Set.image_singleton, Submodule.mem_span_singleton] at this
      obtain ⟨c, hc'⟩ := this
      have := hom_inj (C.poly y) one_pos ((one_smul ℝ _).trans hc'.symm)
      exact a.2 (this ▸ hu)
    obtain ⟨c, c0, e2, fF⟩ := k1 Z hZ u hu uZ
    have p1 : 0 < HF (X y) Z z := by
      have := (HF_form hw fF).2 _ fun q => aZ ((k2 Z).1 q)
      rw [e2] at this; exact pos_of_mul_pos_right this c0.le
    have p2 : 0 < HF (X y) Z (hom (X y) a.1) := (HF_form (C.poly y) (hZ y)).2 _ aZ
    have t0 : 0 < t := by rw [ht, map_smul, smul_eq_mul] at p1; exact pos_of_mul_pos_left p1 p2.le
    refine ⟨t⁻¹, inv_pos.2 t0, ?_⟩
    show Ψ (hom (X y) a.1) = _
    rw [← zz, ht, map_smul, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
  choose c c0 hc' using all
  choose d d0 hd using P.P_vec y
  refine ⟨fun i => (d i)⁻¹ * c i, fun i => ⟨mul_pos (inv_pos.2 (d0 i)) (c0 i), ?_⟩⟩
  show Ψ (hom (P.P y) i) = _
  have : hom (P.P y) i = (d i)⁻¹ • vec H y i := by rw [hd, smul_smul, inv_mul_cancel₀ (d0 i).ne', one_smul]
  rw [this, map_smul, hc', smul_smul]; rfl

end

/-- SOURCE: "Every realization w of P is equivalent to P_y for exactly one y ∈ S."
HAND PROOF. Let `w` be a realization of `P`. The facets `q_k = 0` of the host at `u = gv` are facets of `P` with the same vertices, so by (H3), applied to the vectors `ŵ_a` and the forms of these facets of `w`, there are a point `y_u` and a linear bijection `Ψ_u`
that carries the vectors of the host at `u` and `y_u` to positive multiples of the `ŵ_a`. For `p ∈ I_u` the form of the facet `M_p` of `w`, composed with `Ψ_u`, vanishes at the vertices of the host on `p = 0`; so it is a multiple of `p[y_u]`, and the factor is positive, because both are positive at the other vertices.
Let `{u, u'}` be an edge of `Γ₀`. The map `Ψ_{u'}⁻¹Ψ_u` satisfies the hypothesis of Lemma `lem:edge`. In the case `y_{u'} = sy_u`, `Ψ_u = cΨ_{u'}s` two different vertices of `w` would have the same ray. So `y_{u'} = y_u` and `Ψ_u = cΨ_{u'}` with `c > 0`. By (P2) one `y` and one `Ψ` serve for all `u ∈ V₀`.
Let `a` be a vertex of `X_y` outside `V₀` and `z = Ψ⁻¹(ŵ_a)`. The forms of the facets of `X_y` that contain `a` and meet `V₀` vanish at `z`, so `z` is a multiple of the vector of `a` by (P3). A facet through a vertex of `V₀` that does not contain `a` shows that the factor is positive. So `w ~ P_y`.
If `w ~ P_y` and `w ~ P_{y'}`, both projective maps satisfy the statement at the two ends of an edge, and the step along the edge gives `y' = y`.
FIDELITY. `IsProjIso (P y) w (refl)` is the paper's `~` (a linear bijection of `E` that carries each vertex vector to a positive multiple, with the names kept), `Real (P y₀)` is the set of the realizations of the polytope `P`, the common combinatorial type of the `P_y` (`P_comb`). The setup of Section "The polytopes" is in the hypotheses: the paper takes this table from the companion paper [MF, Step 4.h] and
Lemma `lem:star`, and this theorem does not prove it. The space of (H3) is `E` itself; each space of dimension `d + 1` is isomorphic to it. `ω` and `N` are any numbers, and `d = m + 1` is any. The fields (H2) and `N ≤ |U|` are not used in the proof. In "One point" the paper uses a free edge, here any edge serves. -/
theorem every_realization [Fintype G] (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {H : HostSys ρ D ω N} (P : Glued H)
    (y0 : S) (w : PT4.G.Real (P.P y0)) : ∃! y, IsProjIso (P.P y) w.1 (Equiv.refl _) := by
  have hc : ∀ y, IsCombIso (P.P y) w.1 (Equiv.refl _) := fun y => by
    have := PT4.G.comb_trans (P_comb C hn P y y0) w.2.2; exact this
  haveI : Nonempty S := ⟨y0⟩
  obtain ⟨y, hy⟩ := all_vertices C hn P w.2.1 hc nf
  refine ⟨y, hy, fun y' hy' => ?_⟩
  -- the two projective maps
  have at' : ∀ y, IsProjIso (P.P y) w.1 (Equiv.refl _) → ∃ Ψ, ∀ g o, At w.1 g o y Ψ := by
    rintro y ⟨Ψ, k, hk⟩
    refine ⟨Ψ, fun g o a => ?_⟩
    obtain ⟨c, c0, e⟩ := P.P_vec y (.inr (g, ⟨o, a⟩))
    exact ⟨c * k (.inr (g, ⟨o, a⟩)), mul_pos c0 (hk _).1, by rw [e, map_smul, ← smul_smul]; exact congrArg (c • ·) (hk _).2⟩
  obtain ⟨Ψ, h⟩ := at' y hy
  obtain ⟨Ψ', h'⟩ := at' y' hy'
  obtain ⟨u, u', e, -⟩ := C.G4
  obtain ⟨g, o, rfl⟩ := H.orb u e.1
  obtain ⟨g', o', rfl⟩ := H.orb u' e.2.1
  exact (at_edge C hn P w.2.1 hc nf e (h g o) (h' g' o')).1

end PL.N2

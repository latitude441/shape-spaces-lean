/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.SetupExists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. `sectionFourTwo`. Let P be a polytope with |G| large hosts. A facet of P with a side or a cube vertex of a host is a facet q_k = 0 of this host: this is a field of the record of the large hosts, and it comes from (L2) and the list of the facets of P. All vertices of such a facet are vertices of the host. The converse is a field too, and the facets
   F(t,c,J) of the valid triples contain sides. The Steps 4.a to 4.e are the theorems `three_kinds`, `full_facets_and_cycles`, `sides_fixed`, `cube_fixed` and `flag_fixed`. An automorphism alpha has some g such that s(g)^(-1) alpha is as in Step 4.b, and by Step 4.e it is the identity.
2. `steps_for_the_polytope`. For each G-carrier the cuts exist by Lemma 3.4 (`datX_ex`). For these cuts and all large N there are hosts at v_0 with a large layout for which the facts on the layout and the record of the large hosts hold with one bound b (`steps_ex`), and the polytopes P_y exist (`gluedX_ex`). Then apply 1. The map s is injective (`sg_inj`).
3. `bounded_coordinates`. A permutation of the coordinates does not change the sum of their squares. |y_i| <= 1 + y_i^2. The last entry of b(y) gives 1 + |y|^2, and then the others give y.
4. `sets_carried_around`. The element g takes X_y to X_(gy), and each form at gv for gy, at the point gx, has the value of a form of the same kind at v for y at the point x (Lemma 3.3 and the same rule for the facet forms and for h_v). So g K_y is contained in K_(gy). The same for the inverse of g gives equality. For U_v use the forms in I_v and I_(gv).

=== FIDELITY
Printed (4.1): "each facet of P that contains a side or a cube vertex of a large host is a facet q_k=0 of this host, and all its vertices are vertices of this host. Conversely, each facet of a large host that contains a side or a cube vertex is by (L2) one of the facets q_k=0, so it is a facet of P with the same vertices.
In particular all F(t,c,J) are facets of P." Lean: the fields `own`, `conv` and `full` of `SectionFourTwo`.
Printed Steps: (4.a) "alpha maps the set of all cube vertices to itself and the set of all sides to itself." (4.b) "There is a g in G such that s(g)^(-1) alpha maps the sides a_t of the host at v_0 to themselves, in their cyclic order up to a rotation or a reflection, and in the same way the sides b_c of this host, and the cube vertices of this host
to themselves." (4.c) "alpha' fixes each side." (4.d) "alpha' fixes each cube vertex." (4.e) "alpha' is the identity." and "So alpha=s(g)". Lean: the fields `kinds`, `cycles`, `sides`, `cube`, `flag` and `exact`.
`steps_for_the_polytope` says that all this holds for the printed construction, for each G-carrier, with no hypothesis on hosts. As in the print one point y_0 is fixed. The hosts are those of one construction with N_* = N; the size of the hosts comes last. A host is described as the polar of a polytope Q: its vertices are the forms, and its facets q_k = 0
are the vertices of Q, so F(t,c,J) is the facet of the point (cell, J). The bound b holds for all bounded numbers.
Printed (Section 3.6): "s(g) in Aut(P)" and "s is injective". Lean: the field `exact` and the clause with `sg`.
Printed (Section 3.2): "|gy|=|y|", "b(y)=(b_1,...,b_(n+1))(y)=(y,1)/(1+|y|^2) in [-1,1]^(n+1). The point y is determined by b(y), and b_(n+1)(gy)=b_(n+1)(y)." Lean: `bounded_coordinates`, where g acts by a permutation of the coordinates.
Printed (after Lemma 3.3): "K_y=X_y intersect {all E^r_l[y]>=0} intersect {all h_v[y]>=0}, U_v[y]={h_v[y]<=0, p>=0 for all p in I_v}. So gK_y=K_(gy) and gU_v[y]=U_(gv)[gy]." Lean: `sets_carried_around` with `KK` and `UU`, for each natural number omega.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `steps_for_the_polytope` SAME, for (4.1), its converse, the F(t,c,J), the Steps 4.a to 4.e and the last line of Section 4.2, at the one fixed point y_0 and with the host given by its polar polytope, not by the list (L1) to (L8).
`sectionFourTwo` WEAKER: the records `Large` and `Facts` are hypotheses, and `Large` contains (4.1); `steps_for_the_polytope` supplies them. `bounded_coordinates` SAME. `sets_carried_around` SAME.
-/

namespace NamelessShapes.Remarks

open Module Matrix PT4.Ari
open PL.N2 PL.N2.Ex PL.N2.Gl
open PT4.Fp (Reg)
open PT4.G (Cls)
open PT4Fin (IsFacet Eh hom)
open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical

section
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}

/-- What Section 4.2 proves about the polytope `P` with its large hosts `L`: the equation (4.1), its converse, the Steps 4.a to 4.e, and the conclusion. `H` is one large host; the host at `g v₀` has the vertices `L.lg (g, u)`, and
`L.act g` is `s(g)`. -/
structure SectionFourTwo {H : Host r} {W : Type} {P : W → Fin (r + 4) → ℝ} {b : ℕ} (L : Large H G W P b) : Prop where
  /-- the equation (4.1): a facet of `P` that contains a side or a cube vertex of a large host is a facet `q_k = 0` of this host, and all its vertices are vertices of this host -/
  own : ∀ F, IsFacet P F → ∀ g u, H.sideU u ∨ H.cubeU u → L.lg (g, u) ∈ F → (∃ q ∈ H.Ex, F = L.Fq g q) ∧ ∀ w ∈ F, ∃ u', w = L.lg (g, u')
  /-- the converse -/
  conv : ∀ g, ∀ q ∈ H.Ex, (∃ u, (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) → IsFacet P (L.Fq g q)
  /-- "In particular all `F(t, c, J)` are facets of `P`" -/
  full : ∀ g x z J, H.valid x z J → IsFacet P (L.Fq g (H.pt x z J))
  /-- Step 4.a -/
  kinds : ∀ α : Equiv.Perm W, IsCombIso P P α → α '' {w | L.Cube w} = {w | L.Cube w} ∧ α '' {w | L.Side w} = {w | L.Side w}
  /-- Step 4.b -/
  cycles : ∀ α : Equiv.Perm W, IsCombIso P P α → ∃ g, L.Keeps ((L.act g)⁻¹ * α)
  /-- Step 4.c -/
  sides : ∀ α' : Equiv.Perm W, IsCombIso P P α' → L.Keeps α' → (∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a i)) ∧ ∀ j, α' (L.lg (1, .b j)) = L.lg (1, .b j)
  /-- Step 4.d -/
  cube : ∀ α' : Equiv.Perm W, IsCombIso P P α' → L.Keeps α' → ∀ i t, α' (L.lg (1, .c i t)) = L.lg (1, .c i t)
  /-- Step 4.e -/
  flag : ∀ α' : Equiv.Perm W, IsCombIso P P α' → L.Keeps α' → α' = 1
  /-- "So `α = s(g)`" -/
  exact : ∀ α : Equiv.Perm W, IsCombIso P P α ↔ ∃ g, α = L.act g

omit [Fintype G] in
/-- The equation (4.1), its converse and the Steps 4.a to 4.e hold for each polytope with a system of large hosts whose facts hold. -/
theorem sectionFourTwo {H : Host r} {W : Type} [Finite W] {P : W → Fin (r + 4) → ℝ} {b : ℕ} (F : H.Facts b) (L : Large H G W P b) : SectionFourTwo L where
  own A hA g u hu hm := by
    obtain ⟨q, hq, e⟩ := L.own A hA g u hu hm
    refine ⟨⟨q, hq, e⟩, fun w hw => ?_⟩
    rw [e] at hw
    obtain ⟨u', -, h⟩ := hw
    exact ⟨u', h.symm⟩
  conv g q hq h := L.isf g q hq h
  full g _ _ _ h := L.fac_pt g h
  kinds _ hα := L.three_kinds F hα
  cycles _ hα := L.full_facets_and_cycles F hα
  sides _ hα K := L.sides_fixed F hα K
  cube _ hα K := L.cube_fixed F hα K
  flag _ hα K := L.flag_fixed F hα K
  exact α := ⟨fun h => L.aut_exact F h, by rintro ⟨g, rfl⟩; exact L.act_aut g⟩

/-- **Section 4.2 for the polytopes of Section 3.5.** Let `d = r + 4 ≥ 4`, let `S` be a closed non-empty basic set, `X` a `G`-carrier over `S`, `G` acting on `S` by regular maps with `|g y| = |y|`, with regular entries, such that no
reflection in `G` fixes a point of `S`, and let `y₀` be a point of `S`. Then there are cuts, a number `b` and a number `N₀` such that for all `N ≥ N₀` there are hosts for which the polytopes `P_y` exist and have more than `N` vertices, and for
all such polytopes: `P_{y₀}` has the `|G|` large hosts, with one bound `b` for all bounded numbers; the equation (4.1), its converse, the Steps 4.a to 4.e and `Aut(P) = s(G)` hold; and `s` is injective. -/
theorem steps_for_the_polytope (cl' : IsClosed (Basic E0 H0)) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (y₀ : Basic E0 H0) :
    ∃ (D : CutData G X V0) (b N₀ : ℕ), ∀ N, N₀ ≤ N → ∃ (h : Host r) (H : HostSys ρ D 40 0), h.N = N ∧ h.Facts b ∧ N < Nat.card (Nm H) ∧ Nonempty (Glued H) ∧ Function.Injective (sg C H) ∧
      ∀ P : Glued H, ∃ L : Large h G (Nm H) (P.P y₀) b, (∀ g, L.act g = sg C H g) ∧ SectionFourTwo L := by
  have hne : (Basic E0 H0).Nonempty := ⟨_, y₀.2⟩
  obtain ⟨T⟩ := datX_ex (by omega) cl' hne C nf hn ga
  obtain ⟨Sr, b, N0, K⟩ := steps_ex C hne hn T y₀
  refine ⟨T.D, b, max (Sr.L + 10) N0, fun N hN => ?_⟩
  obtain ⟨H, h1, h2, h3⟩ := K N ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
  refine ⟨_, H, rfl, h2, h1, gluedX_ex C nf hn ga ρr T H, sg_inj C y₀ H, fun P => ?_⟩
  obtain ⟨L, hL⟩ := h3 P
  exact ⟨L, hL, sectionFourTwo h2 L⟩
end

/-! ## The equation (3.2) and the text after it -/

/-- **Section 3.2.** For an element of `G` that permutes the coordinates of `ℝ^n`: `|g y| = |y|`, `b_{n+1}(g y) = b_{n+1}(y)`; the numbers `b_i(y)` lie in `[-1, 1]`; and `y` is determined by `b(y)`. The index of the last coordinate is `none`. -/
theorem bounded_coordinates {n : ℕ} : (∀ (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ), nsq (fun i => y (π i)) = nsq y ∧ bb (fun i => y (π i)) none = bb y none) ∧
    (∀ (y : Fin n → ℝ) i, bb y i ∈ Set.Icc (-1 : ℝ) 1) ∧ Function.Injective (bb : (Fin n → ℝ) → Option (Fin n) → ℝ) := by
  have h : ∀ (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ), nsq (fun i => y (π i)) = nsq y := fun π y => Equiv.sum_comp π fun i => y i ^ 2
  refine ⟨fun π y => ⟨h π y, ?_⟩, fun y i => abs_le.1 (bb_abs y i), fun y y' e => bb_inj fun i => congrFun e i⟩
  show 1 / (1 + nsq _) = 1 / (1 + nsq _); rw [h]

/-! ## The sets `K_y` and `U_v[y]` -/
section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- `K_y = X_y ∩ {all E^r_l[y] ≥ 0} ∩ {all h_v[y] ≥ 0}` -/
def KK (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω : ℕ) (y : Basic E0 H0) : Set (Fin (m + 1) → ℝ) :=
  {x | x ∈ convexHull ℝ (Set.range (X y)) ∧ (∀ v w, Eg X V0 v w → ∀ r, 0 ≤ D.Ec ρ s(v, w) r y (1, x)) ∧ ∀ v ∈ V0, 0 ≤ hv D ω v y (1, x)}

/-- `U_v[y] = {h_v[y] ≤ 0, p ≥ 0 for all p in I_v}` -/
def UU (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω : ℕ) (v : V) (y : Basic E0 H0) : Set (Fin (m + 1) → ℝ) :=
  {x | hv D ω v y (1, x) ≤ 0 ∧ ∀ p ∈ IN D v, 0 ≤ fm ρ D p y (1, x)}

/-- **After Lemma 3.3.** `g K_y = K_{gy}` and `g U_v[y] = U_{gv}[gy]`. -/
theorem sets_carried_around (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) (ω : ℕ) (g : G) (y : Basic E0 H0) :
    ((ρ g).1 *ᵥ ·) '' KK ρ D ω y = KK ρ D ω (g • y) ∧ ∀ v ∈ V0, ((ρ g).1 *ᵥ ·) '' UU ρ D ω v y = UU ρ D ω (g • v) (g • y) := by
  have ac1 : ∀ (g : G) (x : Fin (m + 1) → ℝ), ((1, (ρ g).1 *ᵥ x) : Eh (m + 1)) = ac (ρ g).1 (1, x) := fun _ _ => rfl
  have back : ∀ (g : G) (x : Fin (m + 1) → ℝ), (ρ g).1 *ᵥ ((ρ g⁻¹).1 *ᵥ x) = x := fun g x => by
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one]; exact Matrix.one_mulVec x
  have hull : ∀ (g : G) (y : Basic E0 H0) x, x ∈ convexHull ℝ (Set.range (X y)) → (ρ g).1 *ᵥ x ∈ convexHull ℝ (Set.range (X (g • y))) := fun g y x hx => by
    have h := Set.mem_image_of_mem (ρ g).1.mulVecLin hx
    rw [LinearMap.image_convexHull] at h
    refine convexHull_mono ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨g • a, C.equi g y a⟩
  -- a form of a facet is non-negative on the polytope
  have fac : ∀ (y : Basic E0 H0) Z, Fc X Z → ∀ x ∈ convexHull ℝ (Set.range (X y)), 0 ≤ HF (X y) Z (1, x) := fun y Z hZ x hx => by
    have h := HF_form (C.poly y) (hZ y)
    have cv : Convex ℝ {x : Fin (m + 1) → ℝ | 0 ≤ HF (X y) Z (1, x)} := by
      intro x hx x' hx' a b ha hb hab
      have e : ((1, a • x + b • x') : Eh (m + 1)) = a • (1, x) + b • (1, x') := Prod.ext (by simp [hab]) rfl
      show 0 ≤ HF (X y) Z (1, a • x + b • x')
      rw [e, map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hx')
    refine convexHull_min ?_ cv hx
    rintro _ ⟨i, rfl⟩
    by_cases q : i ∈ Z
    · exact (h.1 i q).ge
    · exact (h.2 i q).le
  have one : ∀ (g : G) (y : Basic E0 H0) x, x ∈ KK ρ D ω y → (ρ g).1 *ᵥ x ∈ KK ρ D ω (g • y) := by
    rintro g y x ⟨h1, h2, h3⟩
    refine ⟨hull g y x h1, fun v w e r => ?_, fun v hv0 => ?_⟩
    · obtain ⟨p', hp', k⟩ := fm_smul C hn g (g⁻¹ • v) (.inr ⟨s(v, w), r⟩) (by rw [smul_inv_smul]; exact ⟨Sym2.mem_mk_left _ _, v, w, e, rfl⟩)
      have k := k y (1, x)
      rw [ac1]
      refine le_of_le_of_eq ?_ k.symm
      rcases p' with Z | ⟨l, r'⟩
      · exact fac y Z hp'.1 x h1
      · obtain ⟨-, v', w', e', q⟩ := hp'
        dsimp only at q
        subst q
        exact h2 v' w' e' r'
    · have k := hv_smul C hn D ω g (g⁻¹ • v) y (1, x)
      rw [smul_inv_smul] at k
      rw [ac1, k]; exact h3 _ (C.inv0 _ _ hv0)
  have two : ∀ (g : G) (y : Basic E0 H0) v x, x ∈ UU ρ D ω v y → (ρ g).1 *ᵥ x ∈ UU ρ D ω (g • v) (g • y) := by
    rintro g y v x ⟨h1, h2⟩
    refine ⟨by rw [ac1, hv_smul C hn]; exact h1, fun p hp => ?_⟩
    obtain ⟨p', hp', k⟩ := fm_smul C hn g v p hp
    rw [ac1, k]; exact h2 p' hp'
  refine ⟨Set.Subset.antisymm ?_ fun x hx => ⟨(ρ g⁻¹).1 *ᵥ x, ?_, back g x⟩, fun v _ => Set.Subset.antisymm ?_ fun x hx => ⟨(ρ g⁻¹).1 *ᵥ x, ?_, back g x⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact one g y x hx
  · have := one g⁻¹ _ x hx; rwa [inv_smul_smul] at this
  · rintro _ ⟨x, hx, rfl⟩; exact two g y v x hx
  · have := two g⁻¹ _ _ x hx; rwa [inv_smul_smul, inv_smul_smul] at this
end

end NamelessShapes.Remarks

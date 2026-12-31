/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StarExists
public import Library.NamelessSpaces.ExactSetup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the construction of Sections 3.3 to 3.6 with the hosts of Section 4.1; the equation (4.1), the Steps 4.a to 4.e and the last line of Section 4.2.
1. `setup_ex`. Lemma 3.1 gives a carrier that does not depend on y, for each finite group G of orthogonal matrices with entries in Q(kappa), kappa a coordinate on S. `setup_line`: the hypotheses hold for the trivial group and a line.
2. `datX_ex`. Lemma 3.4 for stars with hosts of every large size (`lem_starX`) gives the cuts with the printed formulas and the stars sigma_v that have hosts from one shape for all large sizes.
3. `glue_polX`, `gluedX_ex`. The truncated polytope K_y and the hosts are glued along the facets h_v = 0. This gives the polytopes P_y of Section 3.6, with the printed list of their facets.
4. `aut_exact`, `aut_exact_order`. The Steps 4.a to 4.e give for each automorphism alpha of P an element g such that s(g)^(-1) alpha is the identity. The bound for N_* comes before the group, the names and the polytope.
5. `exact_ex`. Choose the cuts by 2, the hosts at v_0 with N_* large and the polytopes by 3. By 4 each automorphism of P_y is an s(g), and each s(g) is an automorphism.
6. `sg_inj`. If s(g) = s(h), then the vertex (v_0, a) of a host goes to (g v_0, a) and to (h v_0, a). So g v_0 = h v_0 as names of hosts, and g = h. A host has a vertex, because its vectors span the space.
7. `exact_setup`. Put 1 and 5 together, with the homeomorphism of Lemma 3.7. `exact_line` is the case of the group {1, -1} and a line, with no hypothesis.

=== FIDELITY
Printed (Section 4.2): "By Section 3.6 the facets of P are the facets q_k=0 of the hosts, and a bounded number of other facets, the M_p and the facets of X_y without a vertex in V_0."
Lean: `gluedX_ex` says that polytopes with exactly these facets exist (record `Glued`).
Printed: "So alpha=s(g), and the proof of Theorem D is complete." and (Section 3.6) that s(g) is in Aut(P) and s is injective.
Lean: `exact_ex`: for each G-carrier over a closed non-empty basic set S there are cuts and N_0 such that for all N >= N_0 there are hosts with which P has more than N vertices, the polytopes P_y exist, and for all of them the automorphisms of P_y are exactly the s(g).
`sg_inj`: s is injective. `exact_setup`: the same for each group and set as after the reductions of Section 3.2, with the shape space with names homeomorphic to S.
At the orbits other than that of v_0 the print takes the hosts in any way. Lean takes one choice.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `exact_ex` SAME and `exact_setup` SAME, for "So alpha=s(g)". `sg_inj` SAME, for "s is injective". The others are steps, and each says less than the printed place. `datX_ex` WEAKER than Lemma 3.4: missing is one incidence table, independent of y, for the
new vertices of K_y. `gluedX_ex` WEAKER than Section 3.6: missing are one table for all y and gP_y = P_gy. `aut_exact_order` WEAKER: `Large` is a hypothesis. `setup_ex` WEAKER than Theorem D: missing are the equivariance, the realizations W(y), the marked faces and Aut(P) = s(G). `setup_line` and
`exact_line` WEAKER: one example each.
-/

section
open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2
open PT4.Fp (Reg)
open PT4.Syd (Ed pE IsMirror)
open PT4.Dm (EV Pol)
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical InnerProductSpace

section
variable {m n : ℕ} {G : Type} [Group G]

theorem mv_one (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (x : Fin (m + 1) → ℝ) : (ρ 1).1 *ᵥ x = x := by rw [map_one]; exact Matrix.one_mulVec x
theorem mv_mul (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (g h : G) (x : Fin (m + 1) → ℝ) : (ρ (g * h)).1 *ᵥ x = (ρ g).1 *ᵥ ((ρ h).1 *ᵥ x) := by
  rw [map_mul, Matrix.mulVec_mulVec]; rfl

/-- the matrices as isometries of the Euclidean space -/
noncomputable def isoM (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) : G →* (Ed (m + 1) ≃ₗᵢ[ℝ] Ed (m + 1)) where
  toFun g :=
    { toFun := fun x => pE ((ρ g).1 *ᵥ x.ofLp)
      invFun := fun x => pE ((ρ g⁻¹).1 *ᵥ x.ofLp)
      map_add' := fun x y => congrArg pE (Matrix.mulVec_add _ _ _)
      map_smul' := fun c x => congrArg pE (Matrix.mulVec_smul _ _ _)
      left_inv := fun x => congrArg pE (by show (ρ g⁻¹).1 *ᵥ ((ρ g).1 *ᵥ x.ofLp) = x.ofLp; rw [← mv_mul, inv_mul_cancel, mv_one])
      right_inv := fun x => congrArg pE (by show (ρ g).1 *ᵥ ((ρ g⁻¹).1 *ᵥ x.ofLp) = x.ofLp; rw [← mv_mul, mul_inv_cancel, mv_one])
      norm_map' := fun x => by
        have h : ∀ z : Ed (m + 1), ‖z‖ = Real.sqrt (z.ofLp ⬝ᵥ z.ofLp) := fun z => by
          rw [EuclideanSpace.norm_eq]; congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
        rw [h, h]; congr 1; exact mx_dot (ρ := ρ) g _ _ }
  map_one' := LinearIsometryEquiv.ext fun x => congrArg pE (mv_one ρ x.ofLp)
  map_mul' g h := LinearIsometryEquiv.ext fun x => congrArg pE (mv_mul ρ g h x.ofLp)

theorem isoM_ap (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (g : G) (x : Fin (m + 1) → ℝ) : isoM ρ g (pE x) = pE ((ρ g).1 *ᵥ x) := rfl

theorem isoM_inj {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} (h : Function.Injective ρ) : Function.Injective (isoM ρ) := fun g g' e => h (Subtype.ext (Matrix.ext_of_mulVec_single fun i => by
  have := congrArg (fun f : Ed (m + 1) ≃ₗᵢ[ℝ] Ed (m + 1) => (f (pE (Pi.single i 1))).ofLp) e; exact this))

theorem refl_of {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} {g : G} (h : IsMirror (isoM ρ g)) : IsRefl (ρ g).1 := by
  obtain ⟨v, v0, hv⟩ := h
  refine ⟨v.ofLp, fun k => v0 (congrArg pE k), fun x => ?_⟩
  have h1 : isoM ρ g (pE x) = -(2 • (⟪v, pE x⟫_ℝ / ((‖v‖ : ℝ) ^ 2)) • v - pE x) := by
    rw [hv, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]; rfl
  have i1 : ⟪v, pE x⟫_ℝ = v.ofLp ⬝ᵥ x := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have i2 : (‖v‖ : ℝ) ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have h2 := congrArg WithLp.ofLp h1
  rw [i1, i2] at h2
  have h3 : (ρ g).1 *ᵥ x = -(2 • (v.ofLp ⬝ᵥ x / v.ofLp ⬝ᵥ v.ofLp) • v.ofLp - x) := h2
  rw [h3]; funext k; simp only [two_nsmul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

variable {V : Type} [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S] {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- the action on the names of the vertices -/
@[reducible] def actV (pm : G →* Equiv.Perm V) : MulAction G V := MulAction.compHom V pm

/-- the `G`-carriers with a homomorphism to the permutations are the carriers with an action -/
theorem carrier_conv {pm : G →* Equiv.Perm V} (y0 : S) (C : PL.N1.GCarrier (isoM ρ) S pm X V0) : @Carrier m n G V _ (actV pm) _ S _ ρ X V0 := by
  let _ := actV pm
  have sm : ∀ (g : G) a, g • a = pm g a := fun _ _ => rfl
  have fc : ∀ {y : S} (y') {Z}, IsFace (X y) Z → IsFace (X y') Z := fun {y} y' {Z} h => by have := (C.latt y y' Z).1 h; rwa [Equiv.coe_refl, Set.image_id] at this
  have eg : ∀ {y a b}, PL.N1.Edge0 (X y) V0 a b → Eg X V0 a b := fun h => ⟨h.1, h.2.1, h.2.2.1, fun y' => fc y' h.2.2.2⟩
  have eg' : ∀ {y a b}, Eg X V0 a b → PL.N1.Edge0 (X y) V0 a b := fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 _⟩
  have st : ∀ {a b c d : V}, s(a, b) = s(c, d) → ({a, b} : Set V) = {c, d} := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Set.pair_comm _ _]
  have im : ∀ (g : G) (a b : V), pm g '' {a, b} = {g • a, g • b} := fun g a b => Set.image_pair _ _ _
  refine ⟨C.poly, C.reg, C.latt, fun g y a => congrArg WithLp.ofLp (C.equi g y a), fun g a h => C.inv g a h, fun v hv y => ?_, fun v hv w hw => ?_, fun a ha y => ?_, fun v hv g h => C.G1 g v hv h, fun v w w' h1 h2 ne g h => ?_,
    fun g g1 v w h h' => ?_, ?_⟩
  · refine Eq.trans ?_ (C.P1 y v hv); rw [← Nat.card_coe_set_eq]; rfl
  · exact Relation.ReflTransGen.mono (fun _ _ h => eg h) _ _ (C.P2 y0 v hv w hw)
  · refine Eq.trans (congrArg (fun W : Submodule ℝ (Dual ℝ (Eh (m + 1))) => finrank ℝ W) ?_) (C.P3 y a ha)
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨Z, h1, h2, ⟨v, h3, h4⟩, rfl⟩
      refine ⟨Z, h1, h2, ⟨v, h4, h3⟩, fun b => ⟨HF_nonneg (C.poly y) h1 b, fun h => ?_, (HF_form (C.poly y) h1).1 b⟩⟩
      by_contra k; exact ((HF_form (C.poly y) h1).2 b k).ne' h
    · rintro f ⟨Z, h1, h2, ⟨v, h4, h3⟩, h5⟩
      obtain ⟨c, hc⟩ := (Gl.pol_HF (C.poly y)).kf ⟨Z, h1⟩ (Gl.ve f) fun b hb => by
        have e1 : Gl.ve (HF (X y) Z) ⬝ᵥ PT4.Mf.hm (X y) b = HF (X y) Z (hom (X y) b) := Gl.ve_dot _ (hom (X y) b)
        have e2 : Gl.ve f ⬝ᵥ PT4.Mf.hm (X y) b = f (hom (X y) b) := Gl.ve_dot _ (hom (X y) b)
        rw [e2]; refine (h5 b).2.2 ?_
        by_contra k; exact ((HF_form (C.poly y) h1).2 b k).ne' (e1.symm.trans hb)
      have : f = c • HF (X y) Z := LinearMap.ext fun z => by rw [← Gl.ve_dot, hc, smul_dotProduct, Gl.ve_dot]; rfl
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z, h1, h2, ⟨v, h3, h4⟩, rfl⟩)
  · exact C.G2 y0 v w w' (eg' h1) (eg' h2) ne g (by rw [im]; exact st h)
  · obtain ⟨a, b⟩ := C.G3 y0 v w (eg' h) g g1 (by rw [im]; exact st h')
    exact ⟨refl_of a, fun Z hZ h1 h2 => b Z (hZ y0) h1 h2⟩
  · obtain ⟨v, w, h1, h2⟩ := C.G4 y0
    exact ⟨v, w, eg h1, fun g h => h2 g (by rw [im]; exact st h)⟩
end

section
variable {m n : ℕ} {G : Type} [Group G] [Fintype G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

/--
SOURCE. Section 3 of the paper, Sections "Carriers with a group" to "Exactness" with the reductions of Section "Reductions": the setup of Lemmas `lem:cuts`, `lem:star`, `lem:edge`, `lem:every`, `lem:homeo`; the carrier is that of Lemma `lem:base`.

HAND PROOF. Lemma `lem:base` (`PL.N1.lem_base`) gives a G-carrier that is constant in `y`. The definitions of a carrier in the two files agree: a matrix acts as an isometry, a mirror is a reflection in the hyperplane orthogonal to a vector, and each form that is non-negative on the vertices and zero exactly on a facet `Z` is a
multiple of `H_Z`. With this carrier `every_and_homeo` gives the cuts, the hosts, the polytopes `P_y` and the homeomorphism.

FIDELITY. The group: any finite group of orthogonal matrices (an injective homomorphism `ρ`) with entries in `ℚ(κ)`, where `κ` is the value of the coordinate number `j` on `S`. `S`: a closed non-empty basic set over ℚ on which `G` acts by regular functions that keep `|y|`; no reflection in `G` has a fixed point on `S`. These are the
hypotheses of Theorem D after the reductions, and nothing else is assumed. The carrier has no marked faces (the marks are Lemma `lem:marks`). -/
theorem setup_ex (hm3 : 3 ≤ m) (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ρi : Function.Injective ρ) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
    (κ : ℝ) (j : Fin n) (hj : ∀ y ∈ Basic E0 H0, y j = κ) (hK : ∀ (g : G) i k, (ρ g).1 i k ∈ IntermediateField.adjoin ℚ {κ}) :
    ∃ (V : Type) (_ : Fintype V) (_ : MulAction G V) (X : Basic E0 H0 → V → Fin (m + 1) → ℝ) (V0 : Set V), Carrier ρ X V0 ∧
      ∃ D : CutData G X V0, ∀ N : ℕ, ∃ H : HostSys ρ D 40 N, ∃ P : Glued H, ∀ y0, Nonempty (PT4.G.Cls (P.P y0) ≃ₜ Basic E0 H0) := by
  obtain ⟨V, fV, pm, X, -, C, -⟩ := PL.N1.lem_base (by omega) (isoM ρ) (isoM_inj ρi) (Basic E0 H0) κ j hj (fun g i k => by
    have : (isoM ρ g (EuclideanSpace.single k 1)) i = (ρ g).1 i k := by
      show ((ρ g).1 *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) i = _
      simp
    rw [this]; exact hK g i k) 0
  let _ := actV pm
  have C' : Carrier ρ (fun _ : Basic E0 H0 => X) Set.univ := carrier_conv ⟨_, hne.some_mem⟩ C
  obtain ⟨D, h⟩ := every_and_homeo hm3 cl' hne C' nf hn ga fun g i k => PL.N1.reg_K hj (hK g i k)
  refine ⟨V, fV, inferInstance, _, _, C', D, fun N => ?_⟩
  obtain ⟨⟨H⟩, h2⟩ := h N
  obtain ⟨⟨P⟩, h3⟩ := h2 H
  exact ⟨H, P, fun y0 => ⟨(h3 P y0).2.choose⟩⟩

/-- an instance with no hypothesis: in each dimension `d = m + 1 ≥ 4` the trivial group and the line `S = {(1, t)}` satisfy all hypotheses of `setup_ex`, so carrier, cuts, hosts and glued polytopes exist together -/
theorem setup_line (hm3 : 3 ≤ m) : ∃ (E0 H0 : Finset (MvPolynomial (Fin 2) ℚ)) (_ : MulAction PUnit (Basic E0 H0)) (ρ : PUnit →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (V : Type) (_ : Fintype V) (_ : MulAction PUnit V)
    (X : Basic E0 H0 → V → Fin (m + 1) → ℝ) (V0 : Set V), Infinite (Basic E0 H0) ∧ Carrier ρ X V0 ∧ ∃ D : CutData PUnit X V0, ∀ N : ℕ, ∃ H : HostSys ρ D 40 N, ∃ P : Glued H, ∀ y0, Nonempty (PT4.G.Cls (P.P y0) ≃ₜ Basic E0 H0) := by
  let E0 : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 0 - 1}
  let act : MulAction PUnit (Basic E0 ∅) := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have sm : ∀ (g : PUnit) (y : Basic E0 ∅), g • y = y := fun _ _ => rfl
  have mem : ∀ y : Fin 2 → ℝ, y ∈ Basic E0 ∅ ↔ y 0 = 1 := fun y => by
    simp [Basic, E0, ev, sub_eq_zero]
  have ne : (Basic E0 ∅).Nonempty := ⟨fun _ => 1, (mem _).2 rfl⟩
  have cl' : IsClosed (Basic E0 ∅) := by
    rw [show Basic E0 ∅ = {y | y 0 = 1} from Set.ext mem]; exact isClosed_eq (continuous_apply 0) continuous_const
  have inf : Infinite (Basic E0 ∅) := Infinite.of_injective (fun t : ℝ => (⟨![1, t], (mem _).2 rfl⟩ : Basic E0 ∅)) fun t t' h => by
    have := congrArg (fun y : Basic E0 ∅ => y.1 1) h; simpa using this
  have nf : NoFix (1 : PUnit →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (Basic E0 ∅) := fun g h y => by
    obtain ⟨u, u0, hu⟩ := h
    have h1 := hu u
    have uu : u ⬝ᵥ u ≠ 0 := fun k => u0 (dotProduct_self_eq_zero.1 k)
    rw [mul_div_assoc, div_self uu, mul_one] at h1
    have h2 : u = u - (2 : ℝ) • u := (Matrix.one_mulVec u).symm.trans h1
    refine absurd ?_ u0
    funext k; have := congrFun h2 k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    show u k = 0; linarith
  obtain ⟨V, fV, aV, X, V0, C, D, h⟩ := setup_ex hm3 cl' ne 1 (fun _ _ _ => rfl) nf (fun g y => by rw [sm]) (fun g i => by simp only [sm]; exact Reg.coord i) 1 0 (fun y hy => (mem y).1 hy) fun g i k => by
    show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i k ∈ _
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  exact ⟨E0, ∅, act, 1, V, fV, aV, X, V0, inf, C, D, h⟩
end

end PL.N2

end

section
open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl
open PL.N2.St
open PL.N2.St (xK)
open PT4.Dm (EV Pol fct)
open PT4.Dm (EV Pol)
open PT4.Fp (Reg)
open PT4.Gf (av)
open PT4.Jc (CombJ Edg capJ)
open PT4.Jc (HstJ GeoJ Tb)
open PT4.Mf (chM hm)
open PT4.Syd (FServedG)
open PT4.Syd (sh)
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical
open PL.N2.St (FServedX lem_starX)

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

set_option maxHeartbeats 1600000 in
/-- THE CHOICES EXIST, with hosts in the strong sense.

SOURCE. Section 3 of the paper, Lemma `lem:star` and the choice of the cuts before (eq:P).

HAND PROOF. That of `dat_ex` with `lem_starX` in the place of `lem_star`.

FIDELITY. The hypotheses are those of `dat_ex`; the hosts are chosen after the cuts, so `srv` holds for all numbers of the hosts. -/
theorem datX_ex (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) : Nonempty (DatX ρ X V0) := by
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  obtain ⟨Q, fQ, φ, φi, φr, φg⟩ := names_ex C
  let _ := actA C
  let _ := actF C
  have TF := top_car C φi φr y0
  obtain ⟨L, iL, aL, J, iJ, Cc, ⟨n1, n2, n3, n4, n5, n6⟩, star⟩ := lem_starX hm3 cl hne TF (fun _ _ => rfl) (gc_car C φi φr φg y0)
  let e0 : L → V := fun l => φ (Cc.e0 l)
  let e1 : L → V := fun l => φ (Cc.e1 l)
  have mp : ∀ {v w v' w' : G × Q}, s(v, w) = s(v', w') → s(φ v, φ w) = s(φ v', φ w') := fun h => by have := congrArg (Sym2.map φ) h; simpa using this
  have mp' : ∀ {v w v' w' : G × Q}, s(φ v, φ w) = s(φ v', φ w') → s(v, w) = s(v', w') := fun h => (Sym2.map.injective φi) (by simpa using h)
  have h1 : ∀ l, Eg X V0 (e0 l) (e1 l) := fun l => (edg_iff C φi φr y0 _ _).1 (n2 l)
  have h2 : ∀ v w, Eg X V0 v w → ∃ l, s(v, w) = s(e0 l, e1 l) := fun v w e => by
    obtain ⟨p, rfl⟩ := (φr _).1 e.1
    obtain ⟨q, rfl⟩ := (φr _).1 e.2.1
    obtain ⟨l, hl⟩ := n3 _ _ ((edg_iff C φi φr y0 _ _).2 e)
    exact ⟨l, mp hl⟩
  have h3 : ∀ (g : G) l, s(e0 (g • l), e1 (g • l)) = s(g • e0 l, g • e1 l) := fun g l => by
    have := mp (n6 g l); rw [φg, φg] at this; exact this
  have h4 : ∀ l l', s(e0 l, e1 l) = s(e0 l', e1 l') → l = l' := fun l l' h => by
    have h := mp' h
    obtain ⟨a, ha⟩ := Cc.at0 l
    obtain ⟨a', ha'⟩ : ∃ a', Cc.ed (Cc.e0 l) a' = l' := by
      rcases Sym2.eq_iff.1 h with ⟨k, -⟩ | ⟨k, -⟩
      · rw [k]; exact Cc.at0 l'
      · rw [k]; exact Cc.at1 l'
    have same : ∀ f, (∃ i, Cc.tri l i = f) ↔ ∃ i, Cc.tri l' i = f := fun f => by
      rw [← n4, ← n4]
      rcases Sym2.eq_iff.1 h with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [k1, k2]
      · rw [k1, k2]; exact and_comm
    have ax : Cc.ax _ a' = Cc.ax _ a := by
      by_contra ne
      -- the number `ax a'` is in the range of `q a`
      have sur : ∃ i, Cc.q _ a i = Cc.ax _ a' := by
        have inj : Function.Injective fun i : Fin m => (⟨Cc.q _ a i, (Cc.qp _).ne a i⟩ : {k // k ≠ Cc.ax (Cc.e0 l) a}) := fun i j e => (Cc.qp _).inj a (congrArg Subtype.val e)
        have := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩
        obtain ⟨i, hi⟩ := this.2 ⟨_, ne⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      obtain ⟨i, hi⟩ := sur
      obtain ⟨i', hi'⟩ := (same (Cc.tri l i)).1 ⟨i, rfl⟩
      have t1 := Cc.qt _ a i
      have t2 := Cc.qt _ a' i'
      rw [ha] at t1; rw [ha', hi', ← t1] at t2
      exact (Cc.qp _).ne a' i' ((Cc.hv _ t2).trans hi)
    have := (Cc.qp _).axi ax
    rw [← ha, ← ha', this]
  have t2 : ∀ l, Function.Injective (Cc.tri l) := fun l i j h => by
    obtain ⟨a, ha⟩ := Cc.at0 l
    have t := Cc.qt _ a i
    have t' := Cc.qt _ a j
    rw [ha] at t t'
    exact (Cc.qp _).inj a (Cc.hv _ (t.trans (h.trans t'.symm)))
  have nE : ∀ o : MulAction.orbitRel.Quotient G L, turn G (Ro e0 e1 o) ≠ none → Nonempty (Fin n) := fun o h => by
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨s1, s2⟩ := turn_some hs
    have rf := (C.G3 s s1 _ _ (h1 o.out) s2).1
    by_contra k
    exact nf s rf y0 (Subtype.ext (funext fun i => (k ⟨i⟩).elim))
  choose μ iμ E hE using fun o => idx_ex (turn G (Ro e0 e1 o)) (nE o)
  choose gl hg using out_ex (G := G) (L := L)
  have hs : ∀ l, ∃ σ : ℝ, (gl l • e0 (orbO G l).out = e0 l ∧ gl l • e1 (orbO G l).out = e1 l ∧ σ = 1) ∨ (gl l • e0 (orbO G l).out = e1 l ∧ gl l • e1 (orbO G l).out = e0 l ∧ σ = -1) := fun l => by
    have := h3 (gl l) (orbO G l).out
    rw [hg] at this
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨1, .inl ⟨a.symm, b.symm, rfl⟩⟩
    · exact ⟨-1, .inr ⟨b.symm, a.symm, rfl⟩⟩
  choose σ hσ using hs
  have Xne : ∀ l y, X y (e0 l) ≠ X y (e1 l) := fun l y k => (h1 l).2.2.1 ((C.poly y).2.injective k)
  let th : Basic E0 H0 → L → EV (m + 2) := fun y l => ve (ta (X y (e0 l)) (X y (e1 l)))
  let w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ := fun y l r => σ l * slo _ (E (orbO G l) r) ((gl l)⁻¹ • y)
  have σ1 : ∀ l, σ l = 1 ∨ σ l = -1 := fun l => by rcases hσ l with ⟨-, -, a⟩ | ⟨-, -, a⟩; exacts [.inl a, .inr a]
  obtain ⟨Tb, κ, c, k, ⟨-, hT, -⟩, ⟨κ0, κ1⟩, ⟨c0, -⟩, cc⟩ := star μ (fun o => {p : (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o) // p.1 ≠ .inl 0 ∧ p.2 ≠ .inl 0}) th w (fun _ p => p.1)
    (fun l a => ve_reg (φ := fun y => ta (X y (e0 l)) (X y (e1 l))) (fun z hz => ta_reg C.reg (Xne l) (hz 0) fun k => hz k.succ) a)
    (fun y l => (ve_dot (ta (X y (e0 l)) (X y (e1 l))) (hom (X y) (e0 l))).trans (ta_ends (Xne l y)).1) (fun y l => (ve_dot (ta (X y (e0 l)) (X y (e1 l))) (hom (X y) (e1 l))).trans (ta_ends (Xne l y)).2)
    (fun l r => by
      rcases σ1 l with q | q
      · show Reg E0 H0 fun y => σ l * _
        rw [q]; simpa only [one_mul] using reg_g ga (gl l)⁻¹ (slo_reg ga _ (E (orbO G l) r))
      · show Reg E0 H0 fun y => σ l * _
        rw [q]; simpa only [neg_one_mul] using (reg_g ga (gl l)⁻¹ (slo_reg ga _ (E (orbO G l) r))).neg)
    (fun y l r => by
      show |σ l * _| ≤ 1
      rw [abs_mul, show |σ l| = 1 by rcases σ1 l with q | q <;> rw [q] <;> simp, one_mul]; exact slo_abs _ _ _)
    fun _ p => p.2
  obtain ⟨D, γ, hep, hEc⟩ := cut_ex C hn h1 h2 h3 h4 (tri := Cc.tri) (fun l F => n4 l F) t2 (fun g l i => congrArg Subtype.val (n5 g l i)) E hE gl hg σ hσ Tb (fun o p q i a b => hT o ⟨(p, q), a, b⟩ i) κ (by exact_mod_cast κ0) (by exact_mod_cast κ1) c k c0
  have hε : (fun y : Basic E0 H0 => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ k)⁻¹) = fun y => D.ep y := funext fun y => (hep y).symm
  rw [hε] at cc
  obtain ⟨⟨W, fW, xx, inc, hK⟩, hSt, srv⟩ := cc
  have s0 : ∀ z : EV (m + 2), (Pi.single 0 1 : EV (m + 2)) ⬝ᵥ z = z 0 := fun z => by rw [single_dotProduct, one_mul]
  let ν : Fa X ⊕ (Σ l : L, Fin 3 ⊕ μ (orbO G l)) → FN D := fun p => match p with | .inl F => .inl F.1 | .inr ⟨l, r⟩ => .inr ⟨s(e0 l, e1 l), γ l r⟩
  refine ⟨⟨Q, φ, φi, φr, φg, Fa X ⊕ (Σ l : L, Fin 3 ⊕ μ (orbO G l)), fun v => Fin (m + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (Cc.ed v a))), rrD (ν := fun l => μ (orbO G l)) Cc, fun v => ?_, D, ν, ?_, fun F => ⟨.inl F, rfl⟩, fun p => ?_,
    fun y => cutS Cc Tb (ht X) (Pi.single 0 1) th w κ (fun y => D.ep y) y, fun p y z => ?_, fun v p' => ?_, fun y => capJ Cc (ht X y) (Pi.single 0 1) (D.ep y), fun v y z => ?_, W, xx, fun y => (hK y).1, fun y p b h => ?_,
    fun y v b h => ((hK y).2 (.inr v) (.inl b)).1 h, fun y v a => ((hK y).2 (.inr v) (.inr ⟨v, a⟩)).2 rfl, fun y v z z0 h1 h2 => ?_, fun v => ?_⟩⟩
  · -- the names at a corner are different
    rintro (a | ⟨a, r⟩) (b | ⟨b, r'⟩) h
    · exact congrArg _ (Cc.hv v (Sum.inl.inj h))
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      obtain rfl := Cc.ei v (congrArg Sigma.fst h')
      have := eq_of_heq (Sigma.mk.inj h').2
      rw [this]
  · rintro (F | ⟨l, r⟩) (F' | ⟨l', r'⟩) h
    · exact congrArg _ (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      obtain rfl := h4 _ _ (congrArg Sigma.fst h')
      have := (γ l).injective (eq_of_heq (Sigma.mk.inj h').2)
      rw [this]
  · rcases p with F | ⟨l, r⟩
    · exact .inr ⟨F, rfl⟩
    · exact .inl ⟨Cc.e0 l, Sym2.mem_mk_left _ _, _, _, h1 l, rfl⟩
  · rcases p with F | ⟨l, r⟩
    · exact (ve_dot (HF (X y) F.1) z).symm
    · show D.Ec ρ s(e0 l, e1 l) (γ l r) y z = cutD (ν := fun l => μ (orbO G l)) Cc _ _ _ _ _ (.inr ⟨l, r⟩) ⬝ᵥ _
      rw [hEc, cutD_dot, smul_dotProduct, s0, smul_eq_mul]
      have a1 : ∀ i, ht X y (Cc.tri l i) ⬝ᵥ chM (m + 1) z = HF (X y) (Cc.tri l i).1 z := fun i => ve_dot _ _
      have a2 : th y l ⬝ᵥ chM (m + 1) z = ta (X y (e0 l)) (X y (e1 l)) z := ve_dot _ _
      simp only [a1, a2]; rfl
  · constructor
    · rcases p' with Z | ⟨e, r⟩
      · rintro ⟨a, b⟩
        obtain ⟨i, hi⟩ := (n1 v ⟨Z, a⟩).1 b
        exact ⟨.inl i, congrArg (fun F : Fa X => (.inl F.1 : FN D)) hi⟩
      · rintro ⟨a, v1, w1, b, c⟩
        dsimp only at a c
        obtain ⟨l, hl⟩ := h2 v1 w1 b
        rw [hl] at c; subst c
        obtain ⟨r, rfl⟩ := (γ l).surjective r
        obtain ⟨j, hj⟩ : ∃ j, Cc.ed v j = l := by
          rcases Sym2.mem_iff.1 a with q | q
          · rw [φi q]; exact Cc.at0 l
          · rw [φi q]; exact Cc.at1 l
        subst hj
        exact ⟨.inr ⟨j, r⟩, rfl⟩
    · rintro ⟨i | ⟨a, r⟩, rfl⟩
      · exact ⟨(Cc.Hv v i).2, (n1 v _).2 ⟨i, rfl⟩⟩
      · refine ⟨?_, _, _, h1 (Cc.ed v a), rfl⟩
        rcases Cc.only (Cc.ed v a) v fun i => ⟨_, Cc.qt v a i⟩ with q | q
        · show φ v ∈ s(φ (Cc.e0 _), φ (Cc.e1 _)); rw [← q]; exact Sym2.mem_mk_left _ _
        · show φ v ∈ s(φ (Cc.e0 _), φ (Cc.e1 _)); rw [← q]; exact Sym2.mem_mk_right _ _
  · rw [PT4.Jc.capJ_dot, s0]
    unfold hv
    rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have a1 : ∀ i, ht X y (Cc.Hv v i) ⬝ᵥ chM (m + 1) z = HF (X y) (Cc.Hv v i).1 z := fun i => ve_dot _ _
    simp only [a1]
    congr 1
    · have : ∀ Z : Set V, (if Fc X Z ∧ φ v ∈ Z then HF (X y) Z else 0) z = ∑ i, if (Cc.Hv v i).1 = Z then HF (X y) Z z else 0 := fun Z => by
        by_cases q : Fc X Z ∧ φ v ∈ Z
        · obtain ⟨i, hi⟩ := (n1 v ⟨Z, q.1⟩).1 q.2
          rw [ite_eq_left q, Finset.sum_eq_single i, ite_eq_left (congrArg Subtype.val hi)]
          · intro j _ hj; exact ite_eq_right fun k => hj (Cc.hv v (Subtype.ext (k.trans (congrArg Subtype.val hi).symm)))
          · exact fun k => absurd (Finset.mem_univ i) k
        · rw [ite_eq_right q]
          refine (Finset.sum_eq_zero fun i _ => ite_eq_right fun k => q ?_).symm
          rw [← k]; exact ⟨(Cc.Hv v i).2, (n1 v _).2 ⟨i, rfl⟩⟩
      rw [Finset.sum_congr rfl fun Z _ => this Z, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · show _ * z.1 = _ * z.1
      push_cast; ring
  · have h := ((hK y).2 (.inl p) (.inl b)).1 h
    rcases p with F | q
    · exact ⟨F, rfl⟩
    · exact h.elim
  · obtain ⟨a, b, c⟩ := (hSt y v).2 z z0 h1 h2
    rw [s0] at a; exact ⟨a, b, c⟩
  · have := srv v; exact this
end

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
attribute [instance] DatX.fQ DatX.fP DatX.fI DatX.fW

theorem glue_polX (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (T : DatX ρ X V0) {N : ℕ} (H : HostSys ρ T.D 40 N) (y : Basic E0 H0) :
    (∀ i, 0 < (vec H y i).1) ∧ ∃ h : T.P ⊕ (Σ v : G × H.O, (H.host v.2).K) → EV (m + 2), ∀ _ : Fintype (Nm H), Pol (fun i => chM (m + 1) (vec H y i)) h ∧
      (∀ p i, h (.inl p) ⬝ᵥ chM (m + 1) (vec H y i) = 0 ↔ i ∈ FM H (T.ν p) y) ∧ ∀ v k i, h (.inr ⟨v, k⟩) ⬝ᵥ chM (m + 1) (vec H y i) = 0 ↔ i ∈ FQ H v.1 v.2 k := by
  let GO := G × H.O
  let pt : GO → V := fun v => v.1 • H.base v.2
  have pV : ∀ v, pt v ∈ V0 := fun v => C.inv0 _ _ (H.base_mem _)
  have pti : Function.Injective pt := by
    rintro ⟨g, o⟩ ⟨g', o'⟩ h
    have h : g • H.base o = g' • H.base o' := h
    have e : (g'⁻¹ * g) • H.base o = H.base o' := by rw [mul_smul, h, inv_smul_smul]
    obtain rfl := H.orb_uniq _ _ _ e
    have := C.G1 _ (H.base_mem o) _ e
    exact Prod.ext (inv_mul_eq_one.1 this).symm rfl
  have pts : ∀ u ∈ V0, ∃ v, pt v = u := fun u hu => by obtain ⟨g, o, h⟩ := H.orb u hu; exact ⟨(g, o), h⟩
  choose wv hw using fun v => (T.φr _).1 (pV v)
  have wi : Function.Injective wv := fun v v' h => pti (by rw [← hw, ← hw, h])
  have ws : Function.Surjective wv := fun p => by
    obtain ⟨v, hv⟩ := pts (T.φ p) ((T.φr _).2 ⟨p, rfl⟩)
    exact ⟨v, T.φi ((hw v).trans hv)⟩
  have INw : ∀ v p', p' ∈ IN T.D (pt v) ↔ ∃ i, T.ν (T.r (wv v) i) = p' := fun v p' => by rw [← hw]; exact T.hI _ _
  have cc : ∀ g (z : Eh (m + 1)), ac (ρ g⁻¹).1 (ac (ρ g).1 z) = z := fun g z => by rw [ac_mul, inv_mul_cancel, ac_one]
  have cc' : ∀ g (z : Eh (m + 1)), ac (ρ g).1 (ac (ρ g⁻¹).1 z) = z := fun g z => by rw [ac_mul, mul_inv_cancel, ac_one]
  have fmi : ∀ y p q, (∀ z, fm ρ T.D (T.ν p) y z = fm ρ T.D (T.ν q) y z) → p = q := fun y p q h => by
    have e : T.A y p = T.A y q := dot_inj fun z => by rw [← T.hA, ← T.hA, h]
    exact Sum.inl.inj ((T.polK y).jf (.inl q) (.inl p) 1 (by rw [one_smul]; exact e))
  -- the forms at a corner are forms of the host
  have jex : ∀ v : GO, ∃ j : T.I (wv v) ≃ IN T.D (H.base v.2), ∀ i z, T.A y (T.r (wv v) i) ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = fm ρ T.D (j i).1 (v.1⁻¹ • y) z := by
    rintro ⟨g, o⟩
    choose j hj using fun i => fm_base C hn H g o (T.ν (T.r (wv (g, o)) i)) ((INw (g, o) _).2 ⟨i, rfl⟩)
    refine ⟨Equiv.ofBijective j ⟨fun i i' h => ?_, fun p => ?_⟩, fun i z => by rw [← T.hA]; exact hj i y z⟩
    · refine T.ri _ (fmi y _ _ fun z => ?_)
      have a1 := hj i y (ac (ρ g⁻¹).1 z); have a2 := hj i' y (ac (ρ g⁻¹).1 z)
      rw [cc'] at a1 a2; rw [a1, a2, h]
    · obtain ⟨p', h1, h2⟩ := fm_smul C hn g⁻¹ (g • H.base o) p.1 (by rw [inv_smul_smul]; exact p.2)
      obtain ⟨i, rfl⟩ := (INw (g, o) p').1 h1
      refine ⟨i, Subtype.ext ?_⟩
      obtain ⟨⟨g1, q1⟩, hb⟩ := (T.φr _).1 (H.base_mem o)
      have nm : ∀ p0 : IN T.D (H.base o), ∃ i, T.ν (T.r (g1, q1) i) = p0.1 := fun p0 => (T.hI (g1, q1) p0.1).1 (by rw [hb]; exact p0.2)
      obtain ⟨i1, e1⟩ := nm (j i)
      obtain ⟨i2, e2⟩ := nm p
      show (j i).1 = p.1
      rw [← e1, ← e2]
      refine congrArg T.ν (fmi (g⁻¹ • y) _ _ fun z => ?_)
      have b1 := hj i y z
      have b2 := h2 y (ac (ρ g).1 z)
      rw [cc] at b2
      rw [e1, e2, b2, b1]
  choose j hj using jex
  have hBv : ∀ (v : GO) z, T.B y (wv v) ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = hv T.D 40 (H.base v.2) (v.1⁻¹ • y) z := fun v z => by
    rw [← T.hB, hw, ← hv_smul C hn T.D 40 v.1 (H.base v.2) (v.1⁻¹ • y) z, smul_inv_smul]
  -- the hosts at all corners
  let A' : Unit → T.P → EV (m + 2) := fun _ p => T.A y p
  let B' : Unit → GO → EV (m + 2) := fun _ v => T.B y (wv v)
  let f' : Unit → Au V0 → EV (m + 2) := fun _ b => hm (X y) b.1
  let r' : ∀ v : GO, T.I (wv v) → T.P := fun v i => T.r (wv v) i
  let x' : ∀ v : GO, Unit → (H.host v.2).U → EV (m + 2) := fun v _ u => chM (m + 1) (ac (ρ v.1).1 ((H.host v.2).R (v.1⁻¹ • y) u))
  let s' : ∀ v : GO, Unit → (H.host v.2).K → EV (m + 2) := fun v _ k => ve ((H.host v.2).q (v.1⁻¹ • y) k ∘ₗ ac (ρ v.1⁻¹).1)
  have hs : ∀ (v : GO) k z, s' v () k ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = (H.host v.2).q (v.1⁻¹ • y) k z := fun v k z => by
    show ve _ ⬝ᵥ _ = _
    rw [ve_dot, LinearMap.comp_apply, cc]
  let Z' : ∀ v : GO, Option (T.I (wv v)) ⊕ (H.host v.2).K → (H.host v.2).U → Prop := fun v g u => fct (B' () v) (fun i => A' () (r' v i)) (s' v ()) g ⬝ᵥ x' v () u = 0
  let e : ∀ v : GO, Option (T.I (wv v)) ⊕ (H.host v.2).K ≃ Option (IN T.D (H.base v.2)) ⊕ (H.host v.2).K := fun v => Equiv.sumCongr (Equiv.optionCongr (j v)) (Equiv.refl _)
  have hsur : ∀ (v : GO) (z : EV (m + 2)), ∃ z', chM (m + 1) (ac (ρ v.1).1 z') = z := fun v z => ⟨ac (ρ v.1⁻¹).1 ((chM (m + 1)).symm z), by rw [cc', LinearEquiv.apply_symm_apply]⟩
  have HH : HstJ A' B' r' x' s' Z' := by
    refine ⟨fun v _ => ?_, fun v _ g u => Iff.rfl, fun v _ z h1 h2 k => ?_, fun v u u' h1 h2 => ?_⟩
    · let _ : Fintype (IN T.D (H.base v.2)) := Fintype.ofEquiv _ (j v)
      refine pol_of ((H.host v.2).cone (v.1⁻¹ • y)) ((acE ρ v.1).trans (chM (m + 1))) (e v) fun φ z => ?_
      show _ ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = _
      rcases φ with (_ | i) | k
      · show (-(T.B y (wv v))) ⬝ᵥ _ = (-hv T.D 40 (H.base v.2) (v.1⁻¹ • y)) z
        rw [neg_dotProduct, hBv]; rfl
      · exact hj v i z
      · exact hs v k z
    · obtain ⟨z, rfl⟩ := hsur v z
      rw [hs]
      refine (H.host v.2).H2q _ k z (by rw [← hBv]; exact h1) fun p => ?_
      obtain ⟨i, rfl⟩ := (j v).surjective p
      have := h2 i
      rw [show A' () (r' v i) = T.A y (T.r (wv v) i) from rfl, hj] at this; exact this
    · refine (H.host v.2).H2v (v.1⁻¹ • y) u u' ?_ fun p hp => ?_
      · have h1 : (-(T.B y (wv v))) ⬝ᵥ _ = 0 := h1
        rw [neg_dotProduct, neg_eq_zero, hBv] at h1; exact h1
      · obtain ⟨i, rfl⟩ := (j v).surjective p
        have := h2 i (by show T.A y (T.r (wv v) i) ⬝ᵥ _ = 0; rw [hj]; exact hp)
        have this : T.A y (T.r (wv v) i) ⬝ᵥ _ = 0 := this
        rw [hj] at this; exact this
  -- the forms of the facets of X_y
  have aF : ∀ p (F : Fa X), T.ν p = .inl F.1 → T.A y p = ht X y F := fun p F h => dot_inj fun z => by
    rw [← T.hA, h]; exact (ve_dot (HF (X y) F.1) z).symm
  have PX := pol_HF (C.poly y)
  have hF : ∀ F : {Z : Set V // IsFacet (X y) Z}, ∃ p, T.ν p = .inl F.1 ∧ T.A y p = ve (HF (X y) F.1) := fun F => by
    obtain ⟨p, hp⟩ := T.νF ⟨F.1, fac_const C F.2⟩; exact ⟨p, hp, aF p ⟨F.1, fac_const C F.2⟩ hp⟩
  have tX : ∀ (F : Fa X) a, ht X y F ⬝ᵥ hm (X y) a = 0 ↔ a ∈ F.1 := ht_tab C y
  have ptF : ∀ (v : GO) (F : Fa X), pt v ∈ F.1 → ∃ i, T.ν (T.r (wv v) i) = .inl F.1 := fun v F h => (INw v (.inl F.1)).1 ⟨F.2, h⟩
  have xeq : ∀ a b : V, (∀ F : Fa X, a ∈ F.1 → b ∈ F.1) → b = a := fun a b h => by
    obtain ⟨c, hc⟩ := PX.kv a (hm (X y) b) fun F hF' => (tX ⟨F.1, fac_const C F.2⟩ b).2 (h _ ((tX ⟨F.1, fac_const C F.2⟩ a).1 hF'))
    exact PX.iv a b c hc
  let adj : GO → GO → Prop := fun v v' => Eg X V0 (pt v) (pt v')
  obtain ⟨v1, v2, e12, -⟩ := C.G4
  obtain ⟨w1, rfl⟩ := pts _ e12.1
  obtain ⟨w2, rfl⟩ := pts _ e12.2.1
  have GG : GeoJ A' B' f' r' (fun p b => T.A y p ⬝ᵥ hm (X y) b.1 = 0) adj := by
    refine ⟨fun _ => ⟨Pi.single 0 1, fun z z0 hz => ?_⟩, fun _ z h1 h2 => ?_, fun _ v z z0 h1 h2 => ?_, fun _ p b => ⟨(T.polK y).nn (.inl p) (.inl b), Iff.rfl⟩, fun _ v b => lt_of_le_of_ne ((T.polK y).nn (.inr (wv v)) (.inl b)) (T.tB1 y _ b).symm,
      fun b => ?_, fun _ b z hz => ?_, fun b b' h => ?_, fun _ p hp z hz => ?_, fun _ p p' c _ _ h => Sum.inl.inj ((T.polK y).jf (.inl p) (.inl p') c h), fun v v' a _ _ Θ hΘ => ⟨rfl, ?_⟩, fun v v' => ?_, ⟨w1, w2, e12⟩⟩
    · obtain ⟨c, c0, hc⟩ := PX.comp z fun F => by obtain ⟨p, -, hp⟩ := hF F; rw [← hp]; exact hz p
      have e1 : (Pi.single 0 1 : EV (m + 2)) ⬝ᵥ z = ∑ a, c a := by
        rw [hc, dotProduct_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [dotProduct_smul, single_dotProduct, one_mul, smul_eq_mul]; exact mul_one _
      rw [e1]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => c0 a) fun q => z0 ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => c0 a).1 q.symm
      rw [hc]; exact Finset.sum_eq_zero fun a ha => by rw [this a ha, zero_smul]
    · obtain ⟨c, c0, hc⟩ := (T.polK y).comp z fun φ => by
        rcases φ with p | p
        · exact h1 p
        · obtain ⟨v, rfl⟩ := ws p; exact h2 v
      refine ⟨fun b => c (.inl b), fun v => ∑ a, c (.inr ⟨wv v, a⟩) • T.xx y (wv v) a, fun b => c0 _, fun v => ⟨?_, fun i => ?_⟩, ?_⟩
      · show T.B y (wv v) ⬝ᵥ _ = 0
        rw [dotProduct_sum]; exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, T.tB2, smul_zero]
      · show 0 ≤ T.A y (T.r (wv v) i) ⬝ᵥ _
        rw [dotProduct_sum]; exact Finset.sum_nonneg fun a _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 _) ((T.polK y).nn (.inl _) (.inr ⟨_, a⟩))
      · rw [hc, Fintype.sum_sum_type, Fintype.sum_sigma]
        congr 1
        exact (Fintype.sum_bijective wv ⟨wi, ws⟩ _ _ fun v => rfl).symm
    · obtain ⟨-, a, b⟩ := T.hU y (wv v) z z0 h1 h2
      exact ⟨a, fun v' hv => b _ fun k => hv (wi k)⟩
    · by_contra k; push Not at k
      have := xeq (pt w1) b.1 fun F h => by
        obtain ⟨i, hi⟩ := ptF w1 F h
        have := k w1 i
        rw [show T.A y (r' w1 i) = _ from aF _ F hi, tX] at this; exact this
      exact b.2 (this ▸ pV w1)
    · refine (top_car C T.φi T.φr y).P3 y b z fun F h1 ⟨p, h2⟩ => ?_
      obtain ⟨v, rfl⟩ := ws p
      obtain ⟨i, hi⟩ := ptF v F (by rw [← hw]; exact h2)
      have := hz v i (by rw [show T.A y (r' v i) = _ from aF _ F hi, tX]; exact h1)
      rw [show A' () (r' v i) = _ from aF _ F hi] at this; exact this
    · refine Subtype.ext (xeq b.1 b'.1 fun F h1 => ?_)
      obtain ⟨p, hp⟩ := T.νF F
      have := h p (by rw [aF p F hp, tX]; exact h1)
      rwa [aF p F hp, tX] at this
    · obtain ⟨F, hF'⟩ := (T.νc p).resolve_left fun ⟨u, hu⟩ => by
        obtain ⟨v, rfl⟩ := ws u
        obtain ⟨i, hi⟩ := (T.hI _ _).1 hu
        exact hp v i (T.νi hi)
      show ∃ c : ℝ, z = c • T.A y p
      rw [aF p F hF']
      refine PX.kf ⟨F.1, F.2 y⟩ z fun a ha => ?_
      have ha := (tX F a).1 ha
      have aV : a ∉ V0 := fun k => by
        obtain ⟨v, rfl⟩ := pts a k
        obtain ⟨i, hi⟩ := ptF v F ha
        exact hp v i (T.νi (hi.trans hF'.symm))
      exact hz ⟨a, aV⟩ (by rw [aF p F hF', tX]; exact ha)
    · -- one frame at the two ends of an edge
      let Ψ : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1) := ((chM (m + 1)).trans Θ).trans (chM (m + 1)).symm
      have hΨ : ∀ z, chM (m + 1) (Ψ z) = Θ (chM (m + 1) z) := fun z => LinearEquiv.apply_symm_apply _ _
      have both : ∀ p', p' ∈ IN T.D (pt v) → p' ∈ IN T.D (pt v') → Ap (fm ρ T.D p' y ∘ₗ Ψ.toLinearMap) (fm ρ T.D p' y) := fun p' h1 h2 => by
        obtain ⟨i, rfl⟩ := (INw v _).1 h1
        obtain ⟨i', hi'⟩ := (INw v' _).1 h2
        obtain ⟨c, c0, hc⟩ := hΘ i i' (T.νi hi'.symm)
        refine ⟨c, c0, LinearMap.ext fun z => ?_⟩
        show fm ρ T.D _ y (Ψ z) = c * fm ρ T.D _ y z
        rw [T.hA, T.hA, hΨ]; exact hc _
      obtain ⟨k1, k2⟩ := edge_knows C nf hn T.D a y y Ψ (fun Z a b d => both (.inl Z) ⟨a, b⟩ ⟨a, d⟩)
        fun r => both (.inr ⟨_, r⟩) ⟨Sym2.mem_mk_left _ _, _, _, a, rfl⟩ ⟨Sym2.mem_mk_right _ _, _, _, a, rfl⟩
      have fin : (∃ c : ℝ, 0 < c ∧ ∀ z, Ψ z = c • z) → ∃ c : ℝ, 0 < c ∧ ∀ z, Θ z = c • z := fun ⟨c, c0, hc⟩ => ⟨c, c0, fun z => by
        obtain ⟨z, rfl⟩ := (chM (m + 1)).surjective z
        rw [← hΨ, hc, map_smul]⟩
      by_cases q : ∀ g : G, s(g • pt v, g • pt v') = s(pt v, pt v') → g = 1
      · exact fin (k1 q).2
      · push Not at q
        obtain ⟨g, g1, g2⟩ := q
        rcases k2 g g2 g1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact fin h
        · exact absurd h.symm (nf g (C.G3 g g2 _ _ a g1).1 y)
    · have key : ∀ u, Relation.ReflTransGen (Eg X V0) (pt v) u → ∃ v', pt v' = u ∧ Relation.ReflTransGen adj v v' := fun u h => by
        induction h with
        | refl => exact ⟨v, rfl, .refl⟩
        | tail _ h ih =>
          obtain ⟨q, rfl, hq⟩ := ih
          obtain ⟨q', rfl⟩ := pts _ h.2.1
          exact ⟨q', rfl, hq.tail h⟩
      obtain ⟨q, h1, h2⟩ := key _ (C.P2 _ (pV v) _ (pV v'))
      rwa [pti h1] at h2
  have PG := PT4.Jc.glue_polJ HH GG ()
  have tab := PT4.Jc.HF_tab HH GG ()
  let c : Nm H ≃ Au V0 ⊕ (Σ v : GO, (H.host v.2).U) := {
    toFun := fun i => match i with | .inl a => .inl a | .inr q => .inr ⟨(q.1, q.2.1), q.2.2⟩
    invFun := fun i => match i with | .inl a => .inl a | .inr q => .inr (q.1.1, ⟨q.1.2, q.2⟩)
    left_inv := fun i => by rcases i with a | ⟨g, o, a⟩ <;> rfl
    right_inv := fun i => by rcases i with a | ⟨⟨g, o⟩, a⟩ <;> rfl }
  have cx : ∀ i, PT4.Dm.XV f' x' () (c i) = chM (m + 1) (vec H y i) := fun i => by rcases i with a | ⟨g, o, a⟩ <;> rfl
  have xne : ∀ i, vec H y i ≠ 0 := fun i h => by
    obtain ⟨l, hl⟩ := PG.pos
    have := hl (c i)
    rw [cx, h, map_zero, dotProduct_zero] at this; exact lt_irrefl _ this
  refine ⟨fun i => ?_, PT4.Dm.HF A' s' (), fun iN => ⟨?_, fun p i => ?_, fun v k i => ?_⟩⟩
  · rcases i with a | ⟨g, o, a⟩
    · exact one_pos
    · have n0 := xne (.inr (g, ⟨o, a⟩))
      have P1 := HH.pol (g, o) ()
      refine (T.hU y (wv (g, o)) (chM (m + 1) (vec H y (.inr (g, ⟨o, a⟩)))) (fun h => n0 ((LinearEquiv.map_eq_zero_iff _).1 h)) ?_ fun i => P1.nn (.inl (some i)) a).1
      have h : 0 ≤ (-(T.B y (wv (g, o)))) ⬝ᵥ _ := P1.nn (.inl none) a
      rw [neg_dotProduct] at h; exact neg_nonneg.1 h
  · have := PT4.Dma.pol_rn PG c (Equiv.refl _)
    simp only [cx] at this; convert this; rfl
  · rw [← cx, tab]
    rcases i with a | ⟨g, o, a⟩
    · constructor
      · intro h
        obtain ⟨F, hF'⟩ := T.tA y p a h
        have h : T.A y p ⬝ᵥ hm (X y) a.1 = 0 := h
        rw [aF p F hF', tX] at h; exact ⟨F.1, hF', h⟩
      · rintro ⟨Z, h1, h2⟩
        show T.A y p ⬝ᵥ hm (X y) a.1 = 0
        have fZ : Fc X Z := by
          rcases T.νc p with ⟨u, hu⟩ | ⟨F, hF'⟩
          · rw [h1] at hu; exact hu.1
          · rw [h1] at hF'; rw [Sum.inl.inj hF']; exact F.2
        rw [aF p ⟨Z, fZ⟩ h1, tX]; exact h2
    · constructor
      · rintro ⟨i, rfl, h⟩
        exact ⟨(INw (g, o) _).2 ⟨i, rfl⟩, by rw [T.hA]; exact h⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi⟩ := (INw (g, o) _).1 h1
        obtain rfl := T.νi hi
        rw [T.hA] at h2; exact ⟨i, rfl, h2⟩
  · rw [← cx, tab]
    obtain ⟨g0, o0⟩ := v
    have qk : ∀ a, Z' (g0, o0) (.inr k) a ↔ (H.host o0).inc (.inr k) a := fun a => by
      show s' (g0, o0) () k ⬝ᵥ chM (m + 1) (ac (ρ g0).1 _) = 0 ↔ _
      rw [hs]; exact (H.host o0).table (g0⁻¹ • y) (.inr k) a
    rcases i with a | ⟨g, o, a⟩
    · refine iff_of_false id ?_
      rintro ⟨a', h, -⟩; cases h
    · constructor
      · rintro ⟨u0, h1, h2⟩
        cases h1; exact ⟨_, rfl, (qk _).1 h2⟩
      · rintro ⟨a', h1, h2⟩
        cases h1; exact ⟨_, rfl, (qk _).2 h2⟩

/--
SOURCE. Section 3 of the paper, Section "The polytopes", (eq:P) and the table after it; the paper cites it from the companion paper [MF, Step 4.h].

HAND PROOF. Fix `y`. The vectors of the vertices of `X_y` outside `V₀` and of the vertices of the `P_v` are the vertices of the cone over one polytope `K_y`, whose facet forms are the facet forms of `X_y`, the cuts
and the `h_v` (Lemma `lem:star` (a)). At each `v = gv₀` in `V₀` the host at `v₀` for the point `g⁻¹y`, moved by `g`, has the facet forms `-h_v[y]` and `p[y]`, `p ∈ I_v`, since the cuts and the `h_v` go to each other under `g`
(Lemma `lem:cuts`). The hosts lie in the regions `U_v = {h_v ≤ 0, I_v ≥ 0}`, on which all other forms are positive. So the glue theorem `PT4.Jc.glue_polJ` gives a polytope whose vertices are the vertices outside `V₀` and all
vertices of the hosts, and whose facet forms are the facet forms of `X_y`, the cuts and the further forms `q_k` of the hosts. Two hosts at the ends of an edge fit in one way only (Lemma `lem:edge`), which is the condition `frame` of that theorem.
A form `p` vanishes on the vertices of `X_y` outside `V₀` in its facet and on the vertices with `p = 0` of the hosts at the `v` with `p ∈ I_v`, and on no others: this is the table. The first coordinate of each vertex vector is positive,
as `1 > 0` on `U_v`. After division by it the coordinates are regular over ℚ, by (H1), as the action of `G` on `S` is regular and the entries of the matrices are regular.

FIDELITY. The result is the record `Glued` of the library, which has the printed list of vertices and the three printed kinds of facets, for the cuts of a `Dat` and each system `H` of hosts for them. `C`, `nf`, `hn`: as in Lemma `lem:every`.
`ga`: each element of `G` acts on `S` by functions regular over ℚ; `ρr`: the entries of the matrices of `G` are regular over ℚ as functions on `S` (constant functions; in the paper they lie in `ℚ(κ₁)` and `κ₁` is a coordinate of the points of `S`, and
`G` permutes coordinates). -/
theorem gluedX_ex (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
    (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (T : DatX ρ X V0) {N : ℕ} (H : HostSys ρ T.D 40 N) : Nonempty (Glued H) := by
  have K := glue_polX C nf hn T H
  let P : Basic E0 H0 → Nm H → Fin (m + 1) → ℝ := fun y i k => (vec H y i).2 k / (vec H y i).1
  have PV : ∀ y i, vec H y i = (vec H y i).1 • hom (P y) i := fun y i => by
    have h := (K y).1 i
    refine Prod.ext (mul_one _).symm (funext fun k => ?_)
    show (vec H y i).2 k = (vec H y i).1 * ((vec H y i).2 k / (vec H y i).1)
    rw [mul_div_cancel₀ _ h.ne']
  have ch : ∀ y, PT4.Du.Cht (fun i => chM (m + 1) (vec H y i)) (P y) := fun y => ⟨chM (m + 1), fun i => ((vec H y i).1)⁻¹, fun i => ⟨inv_pos.2 ((K y).1 i), by
    show chM (m + 1) (hom (P y) i) = ((vec H y i).1)⁻¹ • chM (m + 1) (vec H y i)
    rw [congrArg (chM (m + 1)) (PV y i), map_smul, smul_smul, inv_mul_cancel₀ ((K y).1 i).ne', one_smul]⟩⟩
  refine ⟨{ P := P, P_vec := fun y i => ⟨_, (K y).1 i, PV y i⟩, poly := fun y => ?_, reg := fun i k => ?_, facets := fun y F => ?_ }⟩
  · obtain ⟨-, h, hh⟩ := K y
    exact (hh inferInstance).1.dc.poly (ch y)
  · rcases i with a | ⟨g, o, a⟩
    · show Reg E0 H0 fun y => X y a.1 k / 1
      simp only [div_one]; exact C.reg a.1 k
    · obtain ⟨c, c0, hc⟩ := (H.host o).reg
      have n0 : ∀ y, (c (g⁻¹ • y) a • (H.host o).R (g⁻¹ • y) a).1 ≠ 0 := fun y => by
        have h := (K y).1 (.inr (g, ⟨o, a⟩))
        have h : 0 < ((H.host o).R (g⁻¹ • y) a).1 := h
        exact (mul_pos (c0 _ _) h).ne'
      have R1 := reg_g ga g⁻¹ (hc a).1
      have R2 := fun j => reg_g ga g⁻¹ ((hc a).2 j)
      have := (Reg.sum Finset.univ fun j => (ρr g k j).mul (R2 j)).div R1 n0
      refine Eq.mp (congrArg (Reg E0 H0) (funext fun y => Eq.symm ?_)) this
      show (∑ j, (ρ g).1 k j * ((H.host o).R (g⁻¹ • y) a).2 j) / ((H.host o).R (g⁻¹ • y) a).1 = (∑ j, (ρ g).1 k j * (c (g⁻¹ • y) a * ((H.host o).R (g⁻¹ • y) a).2 j)) / (c (g⁻¹ • y) a * ((H.host o).R (g⁻¹ • y) a).1)
      have : ∀ j, (ρ g).1 k j * (c (g⁻¹ • y) a * ((H.host o).R (g⁻¹ • y) a).2 j) = c (g⁻¹ • y) a * ((ρ g).1 k j * ((H.host o).R (g⁻¹ • y) a).2 j) := fun j => by ring
      simp only [this]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (c0 _ _).ne']
  · obtain ⟨-, h, hh⟩ := K y
    obtain ⟨PG, t1, t2⟩ := hh inferInstance
    rw [PG.dc.facets (ch y)]
    have s1 : ∀ p, {i | h (.inl p) ⬝ᵥ chM (m + 1) (vec H y i) = 0} = FM H (T.ν p) y := fun p => Set.ext fun i => t1 p i
    have s2 : ∀ v k, {i | h (.inr ⟨v, k⟩) ⬝ᵥ chM (m + 1) (vec H y i) = 0} = FQ H v.1 v.2 k := fun v k => Set.ext fun i => t2 v k i
    have s3 : ∀ Z : Set V, Z ∩ V0 = ∅ → FM H (.inl Z) y = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z} := fun Z hZ => Set.ext fun i => by
      rcases i with a | q
      · exact ⟨fun ⟨Z', h1, h2⟩ => ⟨a, rfl, by rw [Sum.inl.inj h1]; exact h2⟩, fun ⟨a', h1, h2⟩ => ⟨Z, rfl, by rw [Sum.inl.inj h1]; exact h2⟩⟩
      · refine iff_of_false (fun h => ?_) fun ⟨a', h1, _⟩ => by cases h1
        have : q.1 • H.base q.2.1 ∈ Z ∩ V0 := ⟨h.1.2, C.inv0 _ _ (H.base_mem _)⟩
        rw [hZ] at this; exact this
    constructor
    · rintro ⟨p | ⟨v, k⟩, rfl⟩
      · rw [s1]
        by_cases q : ∃ v, T.ν p ∈ IN T.D (T.φ v)
        · obtain ⟨v, hv⟩ := q
          exact .inr (.inl ⟨T.φ v, (T.φr _).2 ⟨v, rfl⟩, _, hv, rfl⟩)
        · obtain ⟨F, hF⟩ := (T.νc p).resolve_left q
          have e0 : F.1 ∩ V0 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun a ⟨h1, h2⟩ => by
            obtain ⟨v, rfl⟩ := (T.φr a).1 h2
            exact q ⟨v, by rw [hF]; exact ⟨F.2, h1⟩⟩
          exact .inr (.inr ⟨F.1, F.2, e0, by rw [hF, s3 _ e0]⟩)
      · exact .inl ⟨v.1, v.2, k, s2 v k⟩
    · rintro (⟨g, o, k, rfl⟩ | ⟨u, hu, p, hp, rfl⟩ | ⟨Z, h1, h2, rfl⟩)
      · exact ⟨.inr ⟨(g, o), k⟩, s2 _ _⟩
      · obtain ⟨v, rfl⟩ := (T.φr u).1 hu
        obtain ⟨i, rfl⟩ := (T.hI v p).1 hp
        exact ⟨.inl _, s1 _⟩
      · obtain ⟨p, hp⟩ := T.νF ⟨Z, h1⟩
        exact ⟨.inl p, by rw [s1, hp, s3 Z h2]⟩
end

end PL.N2.Gl

end

section
namespace PL.N2.Ex.Large
/-- Steps 4.a to 4.e together: each automorphism of `P` is one of the `s(g)`. -/
theorem aut_exact {r : ℕ} {G W : Type} [Group G] {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ} (L : Large H G W P b) [Finite W] (F : H.Facts b) {α : Equiv.Perm W} (hα : PU6.IsCombIso P P α) : ∃ g, α = L.act g := by
  obtain ⟨g, K⟩ := L.full_facets_and_cycles F hα
  have h : PU6.IsCombIso P P ((L.act g)⁻¹ * α) := PT4.G.comb_trans hα (PT4.G.comb_symm (L.act_aut g))
  exact ⟨g, (inv_mul_eq_one.1 (L.flag_fixed F h K)).symm⟩
end PL.N2.Ex.Large
end

section
namespace PL.N2.Ex.Src

open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical

/--
SOURCE. Section 4 of the paper: the facts on the hosts and Steps `st:kinds`, `st:cycles`, `st:sides`, `st:cube`, `st:flag`, as one statement.

HAND PROOF. The list of the facts on the hosts gives a number `b` that depends only on the data `S` of the columns and caps. Let `N₀ = 2^(r+8) (max(b,c) + 1)`. For `N_* ≥ N₀` the facts (b) to (f) hold for the
large host with the bound `max(b, c)`, and the number of the facets of `P` that do not belong to a large host is at most `c ≤ max(b, c)`. So the five steps apply to `P`: an automorphism agrees with some `s(g)`
on the full facets and on the cycles; after division by `s(g)` it fixes the sides, the cube forms and a flag, so it is the identity.

FIDELITY. `d = r + 4 ≥ 4`. The bound `N₀` depends only on `S` and on `c`; the group `G`, the set `W` of the names of the vertices, the polytope `P` and the setup `Large` come after `N₀` and after `N_*`, so
`P` can have as many vertices as the large hosts need. `c` bounds the number of the facets of `P` that belong to no large host; it does not grow with `N_*`. Two hypotheses stay: `Src` (what the paper recalls from
the companion paper on the columns and the caps) and `Large` (the glued polytope with the property (4.1)). This theorem builds no instance of `Large`. -/
theorem aut_exact_order {r : ℕ} (S : Src r) (c : ℕ) : ∃ N0 : ℕ, ∀ N (hN : S.L + 10 ≤ N), N0 ≤ N →
    ∀ (G W : Type) [Group G] [Finite W] (P : W → Fin (r + 4) → ℝ) (L : Large (S.host N hN) G W P c) (α : Equiv.Perm W), IsCombIso P P α → ∃ g, α = L.act g := by
  obtain ⟨b, hb⟩ := lem_facts S
  refine ⟨2 ^ (r + 8) * (max b c + 1), fun N hN big G W _ _ P L α hα => ?_⟩
  have F := (hb N hN (le_trans (Nat.mul_le_mul_left _ (by omega)) big)).2.2.1
  have m1 : b ≤ max b c := le_max_left _ _
  have F' : (S.host N hN).Facts (max b c) := {
    fb := F.fb.trans m1
    row := fun z => (F.row z).trans (by omega)
    col := fun x => (F.col x).trans (by omega)
    c1A := F.c1A, c1B := F.c1B, c2A := F.c2A, c2B := F.c2B
    c3A := fun x h => (F.c3A x h).trans (by omega)
    c3B := fun x h => (F.c3B x h).trans (by omega)
    c4A := fun x h => (F.c4A x h).trans m1
    c4B := fun x h => (F.c4B x h).trans m1
    d1 := fun k => (F.d1 k).trans m1
    d2 := ⟨F.d2.1, F.d2.2.trans m1⟩
    d3 := F.d3, d3A := F.d3A, d3B := F.d3B, e := F.e, f := F.f, big := big }
  let L' : Large (S.host N hN) G W P (max b c) := { L with oth := L.oth.trans (le_max_right _ _) }
  exact Large.aut_exact L' F' hα

end PL.N2.Ex.Src

end

section
open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Ex
open PT4.Dm (EV Pol fct)
open PT4.Dim (FF Ix)
open PT4.Fp (Reg)
open PT4.Mf (chM hm)
open PT4.Fdm.W.Big
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsCombIso)
open PL.N2.Gl
open PL.N2.St (FServedX servedX_iff)
open scoped Classical

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

end

section
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}

/--
SOURCE. Section 4 of the paper, Section "Proof that s(G) = Aut(P)", steps `st:kinds` to `st:flag` and the last line "So α = s(g)", which is that s is onto in Theorem D; with the facts on the hosts and (4.1).

HAND PROOF. `datX_ex` gives the cuts, `large_all` the large hosts for each `N_*`, `gluedX_ex` the glued polytopes, and `aut_exact_order` (the five steps with the facts on the hosts) says that each automorphism of `P_{y₀}` is one of the `s(g)` when `N_*` is large. All `P_y` have the same face lattice, so this holds for each `y`. The `s(g)` are automorphisms by the equation `P_{gy} ∘ s(g) = g P_y`.

FIDELITY. The hypotheses are those of `every_and_homeo`: `S = Basic E0 H0` is a closed non-empty basic set over ℚ, `C` a carrier with a group, `nf`: no reflection of `G` fixes a point of `S`, `hn`, `ga`: `G` acts on `S` by regular functions that keep `|y|`, `ρr`: the entries of the matrices are regular constants. `d = r + 4 ≥ 4`.
Nothing is assumed from the companion paper. Order of the quantifiers: the cuts, then `N_0`, then `N_*`, then the hosts, then the polytopes. The glued polytopes are the `P_y` of Lemmas 3.6 and 3.7: the first clauses say again that all their realizations are the `P_y`. -/
theorem exact_ex (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ (D : CutData G X V0) (N0 : ℕ), ∀ N, N0 ≤ N → ∃ H : HostSys ρ D 40 0, N < Nat.card (Nm H) ∧ Nonempty (Glued H) ∧ ∀ P : Glued H,
      (∀ y0 (w : PT4.G.Real (P.P y0)), ∃! y, PU6.IsProjIso (P.P y) w.1 (Equiv.refl _)) ∧ ∀ y (α : Equiv.Perm (Nm H)), IsCombIso (P.P y) (P.P y) α ↔ ∃ g : G, α = sg C H g := by
  obtain ⟨T⟩ := datX_ex (by omega) cl' hne C nf hn ga
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  obtain ⟨Sr, c, K⟩ := large_all C hne hn T y0
  obtain ⟨N0, hN0⟩ := Src.aut_exact_order Sr c
  refine ⟨T.D, max N0 (Sr.L + 10), fun N hN => ?_⟩
  have h1 : Sr.L + 10 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨H, hc, hP⟩ := K N h1
  refine ⟨H, hc, gluedX_ex C nf hn ga ρr T H, fun P => ⟨fun y0 w => every_realization C nf hn P y0 w, fun y α => ⟨fun hα => ?_, ?_⟩⟩⟩
  · obtain ⟨L, hL⟩ := hP P
    have : IsCombIso (P.P y0) (P.P y0) α := by
      have := PT4.G.comb_trans (PT4.G.comb_trans (P_comb C hn P y0 y) hα) (P_comb C hn P y y0)
      exact this
    obtain ⟨g, hg⟩ := hN0 N h1 ((le_max_left _ _).trans hN) G (Nm H) (P.P y0) L α this
    exact ⟨g, hg.trans (hL g)⟩
  · rintro ⟨g, rfl⟩; exact sg_comb C P hn g y
end

end PL.N2.Ex

end

section
open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Ex
open PT4.Dm (EV Pol)
open PT4.Fp (Reg)
open PT4.G (Cls)
open PT4Fin (IsFacet)
open PU6 (IsPolytope IsCombIso)
open PL.N2.Gl
open scoped Classical

section
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}

/-- `s` is injective -/
theorem sg_inj (C : Carrier ρ X V0) (y0 : Basic E0 H0) {D : CutData G X V0} {ω N : ℕ} (H : HostSys ρ D ω N) : Function.Injective (sg C H) := fun g g' h => by
  obtain ⟨v, w, ed, -⟩ := C.G4
  obtain ⟨-, o, -⟩ := H.orb v ed.1
  by_cases k : Nonempty (H.host o).U
  · obtain ⟨a⟩ := k
    have := congrArg Prod.fst (Sum.inr.inj (congrArg (fun π : Equiv.Perm (Nm H) => π (.inr (1, ⟨o, a⟩))) h))
    exact (mul_one g).symm.trans (this.trans (mul_one g'))
  · rw [not_nonempty_iff] at k
    have f0 := ((H.host o).cone y0).facet (.inl none)
    refine absurd (LinearMap.ext fun z => ?_) f0.1
    have hz : z ∈ Submodule.span ℝ (Set.range ((H.host o).R y0)) := by rw [((H.host o).cone y0).span]; trivial
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hz
    rw [hz, map_zero, map_zero]
end

section
variable {r n : ℕ} {G : Type} [Group G] [Fintype G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

/--
SOURCE. The paper: Theorem D in the setup of Sections "Carriers with a group" to "Exactness" (after the reductions of Section "Reductions"): Lemmas `lem:every`, `lem:homeo` and Steps `st:kinds` to `st:flag`.

HAND PROOF. Lemma `lem:base` (`PL.N1.lem_base`) gives the carrier, `exact_ex` the cuts, the hosts and the polytopes, and `realization_space_homeo` the homeomorphism.

FIDELITY. The hypotheses are those of `PL.N2.setup_ex`: `G` any finite group of orthogonal matrices with entries in `ℚ(κ)`, `κ` the value of the coordinate `j` on `S`; `S` a closed non-empty basic set over ℚ on which `G` acts by regular functions that keep `|y|`; no reflection in `G` has a fixed point on `S`. `d = r + 4 ≥ 4`.
For all large `N`: the realization space of `P` is homeomorphic to `S`, `s` is injective, and the automorphisms of `P` are exactly the `s(g)`. `P` has more than `N` vertices. -/
theorem exact_setup (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ) (ρi : Function.Injective ρ) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
    (κ : ℝ) (j : Fin n) (hj : ∀ y ∈ Basic E0 H0, y j = κ) (hK : ∀ (g : G) i k, (ρ g).1 i k ∈ IntermediateField.adjoin ℚ {κ}) :
    ∃ (V : Type) (_ : Fintype V) (_ : MulAction G V) (X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ) (V0 : Set V) (C : Carrier ρ X V0) (D : CutData G X V0) (N0 : ℕ), ∀ N, N0 ≤ N → ∃ (H : HostSys ρ D 40 0) (P : Glued H),
      N < Nat.card (Nm H) ∧ (∀ y0, Nonempty (Cls (P.P y0) ≃ₜ Basic E0 H0)) ∧ Function.Injective (sg C H) ∧ ∀ y (α : Equiv.Perm (Nm H)), IsCombIso (P.P y) (P.P y) α ↔ ∃ g : G, α = sg C H g := by
  obtain ⟨V, fV, pm, X, -, C, -⟩ := PL.N1.lem_base (by omega) (isoM ρ) (isoM_inj ρi) (Basic E0 H0) κ j hj (fun g i k => by
    have : (isoM ρ g (EuclideanSpace.single k 1)) i = (ρ g).1 i k := by
      show ((ρ g).1 *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) i = _
      simp
    rw [this]; exact hK g i k) 0
  let _ := actV pm
  have C' : Carrier ρ (fun _ : Basic E0 H0 => X) Set.univ := carrier_conv ⟨_, hne.some_mem⟩ C
  obtain ⟨D, N0, h⟩ := exact_ex cl' hne C' nf hn ga fun g i k => PL.N1.reg_K hj (hK g i k)
  refine ⟨V, fV, inferInstance, _, _, C', D, N0, fun N hN => ?_⟩
  obtain ⟨H, h1, ⟨P⟩, h2⟩ := h N hN
  exact ⟨H, P, h1, fun y0 => ⟨(realization_space_homeo C' nf hn P y0).choose⟩, sg_inj C' ⟨_, hne.some_mem⟩ H, (h2 P).2⟩
end

/-- the group `{1, -1}` of matrices -/
noncomputable def pm1 (d : ℕ) : ℤˣ →* Matrix.orthogonalGroup (Fin d) ℝ where
  toFun g := ⟨((g : ℤ) : ℝ) • 1, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, one_mul]
    have : ((g : ℤ) : ℝ) * ((g : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp
    rw [this, one_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g g' := Subtype.ext (by simp [smul_smul, mul_comm])

/--
SOURCE. The paper, the setup of Theorem D; an example.

HAND PROOF. `G = {1, -1}`, `S = {(1, t) : t ∈ ℝ}` with the trivial action. `-1` is not a reflection, as `d ≥ 2`, and `1` is not one. The entries are rational. So `exact_setup` applies.

FIDELITY. No hypothesis. In each dimension `d = r + 4 ≥ 4` there are polytopes with as many vertices as we want, whose realization space is homeomorphic to a line and whose group of combinatorial automorphisms is `{1, -1}`, not trivial. So the hypotheses of `exact_ex` and of the five steps hold together. -/
theorem exact_line (r : ℕ) : ∃ (E0 H0 : Finset (MvPolynomial (Fin 2) ℚ)) (_ : MulAction ℤˣ (Basic E0 H0)) (V : Type) (_ : Fintype V) (_ : MulAction ℤˣ V) (X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ) (V0 : Set V)
    (C : Carrier (pm1 (r + 3 + 1)) X V0) (D : CutData ℤˣ X V0) (N0 : ℕ), Infinite (Basic E0 H0) ∧ ∀ N, N0 ≤ N → ∃ (H : HostSys (pm1 (r + 3 + 1)) D 40 0) (P : Glued H),
      N < Nat.card (Nm H) ∧ (∀ y0, Nonempty (Cls (P.P y0) ≃ₜ Basic E0 H0)) ∧ Function.Injective (sg C H) ∧ ∀ y (α : Equiv.Perm (Nm H)), IsCombIso (P.P y) (P.P y) α ↔ ∃ g : ℤˣ, α = sg C H g := by
  let E0 : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 0 - 1}
  let act : MulAction ℤˣ (Basic E0 ∅) := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have sm : ∀ (g : ℤˣ) (y : Basic E0 ∅), g • y = y := fun _ _ => rfl
  have mem : ∀ y : Fin 2 → ℝ, y ∈ Basic E0 ∅ ↔ y 0 = 1 := fun y => by
    simp [Basic, E0, ev, sub_eq_zero]
  have ne : (Basic E0 ∅).Nonempty := ⟨fun _ => 1, (mem _).2 rfl⟩
  have cl' : IsClosed (Basic E0 ∅) := by
    rw [show Basic E0 ∅ = {y | y 0 = 1} from Set.ext mem]; exact isClosed_eq (continuous_apply 0) continuous_const
  have inf : Infinite (Basic E0 ∅) := Infinite.of_injective (fun t : ℝ => (⟨![1, t], (mem _).2 rfl⟩ : Basic E0 ∅)) fun t t' h => by
    have := congrArg (fun y : Basic E0 ∅ => y.1 1) h; simpa using this
  have val : ∀ (g : ℤˣ) i k, (pm1 (r + 3 + 1) g).1 i k = if i = k then ((g : ℤ) : ℝ) else 0 := fun g i k => by
    show (((g : ℤ) : ℝ) • (1 : Matrix (Fin (r + 3 + 1)) (Fin (r + 3 + 1)) ℝ)) i k = _
    rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
  have inj : Function.Injective (pm1 (r + 3 + 1)) := fun g g' h => by
    have := (val g 0 0).symm.trans ((congrArg (fun M : Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ => M.1 0 0) h).trans (val g' 0 0))
    rw [if_pos rfl, if_pos rfl] at this
    exact Units.ext (by exact_mod_cast this)
  have nf : NoFix (pm1 (r + 3 + 1)) (Basic E0 ∅) := fun g h y => by
    obtain ⟨u, u0, hu⟩ := h
    have mv : ∀ x : Fin (r + 3 + 1) → ℝ, (pm1 (r + 3 + 1) g).1 *ᵥ x = ((g : ℤ) : ℝ) • x := fun x => by
      show (((g : ℤ) : ℝ) • (1 : Matrix (Fin (r + 3 + 1)) (Fin (r + 3 + 1)) ℝ)) *ᵥ x = _
      rw [smul_mulVec, one_mulVec]
    exfalso
    rcases Int.units_eq_one_or g with rfl | rfl
    · have uu : u ⬝ᵥ u ≠ 0 := fun k => u0 (dotProduct_self_eq_zero.1 k)
      refine u0 (funext fun k => ?_)
      have h1 := congrFun ((mv u).symm.trans (hu u)) k
      rw [mul_div_assoc, div_self uu] at h1
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Units.val_one, Int.cast_one] at h1
      show u k = 0; linarith
    · have h0 := fun k => congrFun ((mv (Pi.single 0 1)).symm.trans (hu (Pi.single 0 1))) k
      have h1 := fun k => congrFun ((mv (Pi.single 1 1)).symm.trans (hu (Pi.single 1 1))) k
      have a0 := h0 0; have a1 := h0 1; have b1 := h1 1
      have z : (1 : Fin (r + 3 + 1)) ≠ 0 := by intro k; have := congrArg Fin.val k; simp [Fin.val_one] at this
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Pi.single_eq_same, Pi.single_eq_of_ne z] at a0 a1 b1
      have c : u 1 = 0 := by
        rcases mul_eq_zero.1 (show (2 * (u ⬝ᵥ Pi.single 0 1) / (u ⬝ᵥ u)) * u 1 = 0 by linarith) with k | k
        · rw [k] at a0; norm_num at a0
        · exact k
      rw [c] at b1; norm_num at b1
  obtain ⟨V, fV, aV, X, V0, C, D, N0, h⟩ := exact_setup cl' ne (pm1 (r + 3 + 1)) inj nf (fun g y => by rw [sm]) (fun g i => by simp only [sm]; exact Reg.coord i) 1 0 (fun y hy => (mem y).1 hy) fun g i k => by
    rw [val]; split_ifs
    · exact intCast_mem _ _
    · exact zero_mem _
  exact ⟨E0, ∅, act, V, fV, aV, X, V0, C, D, N0, inf, h⟩

end PL.N2.Ex

end

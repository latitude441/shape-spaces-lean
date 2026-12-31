/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.LargeLayoutHosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. `datX_table`. The proof of the library theorem `datX_ex` with two more facts from its source `lem_starX`: the families at the vertices are stars, and one table, without y, says which new vertex lies on which form.
2. `hull_iff`. If vectors w_i and forms h_φ describe the cone over a polytope (each vector with all h_φ >= 0 is a non-negative combination of the w_i) and w_i is a positive multiple of (1, x_i), then z is in the convex hull of the x_i if and only if all h_φ(1,z) >= 0: compare the first coordinates.
3. `hull_of_compact`. Let K be compact and given by finitely many linear inequalities. Two extreme points with the same tight inequalities are equal, since otherwise the segment between them could be made longer at one end. So K has finitely many extreme points, and it is their convex hull by the theorem of Krein and Milman.
4. `cell_compact`. If the form 1 is positive at each non-zero vector of the cone {B <= 0, A_i >= 0}, it has a positive minimum on the unit vectors of the cone. So the points z with (1,z) in the cone are bounded.
5. `comb_of_facets`. Each face of a polytope is the intersection of the facets that contain it. So polytopes with the same names of vertices and the same facets have the same faces.
6. `star_transport`. The notion of star does not depend on the coordinates and on the names of the forms.
7. `claimsAB_of`, and from it `lemma_3_4` with the choice of 1. By 1 and 2, K_y is the convex hull of the points x_y(i): the vertices of X_y outside V_0 and the new vertices, divided by their first coordinate, which is positive by the statement on U_v. By the table and 5 the faces do not depend on y. h_v is positive at the old vertices and at the new vertices of the other v', and 0 at those of v. At an old vertex a all cuts and all h_v are positive, so near a the conditions of K_y are those of X_y. The cone h_v = 0, I_v >= 0 is the star of 1. All forms that are not in I_v and all h_(v'), v' not v, are positive on the cell U_v; this gives U_v ∩ K_y = P_v, the pairwise disjointness and by 4 and 3 that U_v is a polytope; it has an inner point because a star has a vector u with h_v(u) < 0 and all p(u) > 0. The hosts are those of the construction.

=== FIDELITY
Printed (Lemma 3.4): "The integer omega, the vectors a^r_l, the number kappa and the function epsilon can be chosen such that the following holds. (a) K_y is a d-polytope, and its face lattice does not depend on y. Its vertices are the vertices of X_y outside V_0, near which K_y=X_y, and the vertices of the facets P_v=K_y ∩ {h_v=0}. The polytope P_v is simple, and its facets are given by exactly the forms in I_v. The U_v[y] are pairwise disjoint d-polytopes with U_v[y] ∩ K_y=P_v, and all facet forms and cuts that are not in I_v and all h_{v'}, v' ≠ v, are positive on U_v[y]. (b) For each v in V_0 the family sigma_v[y]=(h_v[y];I_v[y]), y in S, is a family of stars that has hosts for each N."
Lean: `lemma_3_4`, for a G-carrier (`Carrier`) over a closed non-empty basic set S, with d = m + 1 >= 4, under the assumptions after the reductions of Section 3.2 (`nf`: no reflection of G fixes a point of S; `hn`: |gy| = |y|; `ga`: the action is regular). `CutData` holds the chosen edges, the vectors a^r_l, kappa and epsilon(y) = (C(1+|y|^2)^k)^(-1); omega is a number (40 in the proof). `KK` and `UU` are the printed sets K_y and U_v[y] in ℝ^d, `fm` the facet forms and the cuts, `IN D v` the list I_v, `hv` the form h_v, and a point z is the vector (1,z).
"K_y is a d-polytope": it is the convex hull of the points x y i, which are its vertices (`IsPolytope`: they span ℝ^d affinely and are in convex position). "its face lattice does not depend on y": `IsCombIso` with the identity of the names. "Its vertices are ...": the names are the vertices outside V_0 and further names i, each with a vertex `pt i` in V_0; the vertices of K_y on h_v = 0 are exactly those with `pt i = v`, and they are the vertices of a facet. "near which K_y=X_y": the filter statement. "P_v is simple, its facets are given by exactly the forms in I_v": `IsStar` (Definition 4.1 of the companion paper) says that {h_v = 0, I_v >= 0} is the cone over a simple (d-1)-polytope whose facets are given by the forms p in I_v, each by exactly one, and the fourth clause on U_v says that its points (1,z) are the points of P_v = K_y ∩ {h_v = 0}. "d-polytope" for U_v: the convex hull of finitely many points, with an inner point.
The hosts of (b) are `Hosts`, (H1) to (H3). That they can be taken with a large layout is `NamelessShapes.LargeLayoutHosts.large_hosts_with_layout`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `lemma_3_4` WEAKER. It has every clause of (a), and in (b) stars with hosts for each N. Missing: that kappa is rational (here it is a real number, and the coefficients of the cut vectors are real), and that the coefficients of the family sigma_v are regular in y, which Section 2.4 asks of a family with hosts. `lemma_3_4_rational` in the file `SameCuts` has both.
* `datX_table` WEAKER: one table for the new vertices, and each (h_v; I_v) is a star; it does not have the other clauses of (a).
-/


section
open Module Matrix PT4.Ari
set_option linter.unusedSectionVars false

namespace NamelessShapes.CarrierStars
open PL.N2 PL.N2.Gl
open PL.N2.St (xK FServedX lem_starX)
open PT4.Dm (EV Pol fct)
open PT4.Fp (Reg)
open PT4.Gf (av)
open PT4.Jc (CombJ Edg capJ HstJ GeoJ Tb)
open PT4.Mf (chM hm)
open PT4.Syd (FServedG sh)
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical

/-! ## 1. The cuts of Lemma 3.4 with one table for the new vertices -/

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
attribute [local instance] DatX.fQ DatX.fP DatX.fI DatX.fW

open PL.N2.St in
set_option maxHeartbeats 1600000 in
/-- The choices of Lemma 3.4 exist for each `G`-carrier. The stars at the vertices are stars, and which new vertex lies on which form does not depend on `y`. -/
theorem datX_table (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) : ∃ T : DatX ρ X V0, (∀ y v, PT4.Dm.Star (T.B y v) fun i => T.A y (T.r v i)) ∧
      ∃ Z : T.P → (Σ v, T.W v) → Prop, ∀ y p q, T.A y p ⬝ᵥ T.xx y q.1 q.2 = 0 ↔ Z p q := by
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
    fun y v b h => ((hK y).2 (.inr v) (.inl b)).1 h, fun y v a => ((hK y).2 (.inr v) (.inr ⟨v, a⟩)).2 rfl, fun y v z z0 h1 h2 => ?_, fun v => ?_⟩, ?_, ?_⟩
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
  · exact fun y v => (hSt y v).1
  · exact ⟨fun p q => PL.N2.St.ZK (ν := fun l => μ (orbO G l)) Cc inc (.inl p) (.inr q), fun y p q => (hK y).2 (.inl p) (.inr q)⟩

end


/-! ## 2. Polytopes and half-spaces -/

section
variable {d : ℕ}

theorem hull_iff {U Φ : Type} [Fintype U] [Fintype Φ] {x : U → Fin d → ℝ} {w : U → EV (d + 1)} {h : Φ → EV (d + 1)} (P : Pol w h) {c : U → ℝ} (c0 : ∀ i, 0 < c i) (hw : ∀ i, w i = c i • chM d (hom x i)) (z : Fin d → ℝ) :
    z ∈ convexHull ℝ (Set.range x) ↔ ∀ φ, 0 ≤ h φ ⬝ᵥ chM d (1, z) := by
  constructor
  · intro hz φ
    have cv : Convex ℝ {z : Fin d → ℝ | 0 ≤ h φ ⬝ᵥ chM d (1, z)} := by
      intro a ha b hb s t hs ht hst
      have e : chM d (1, s • a + t • b) = s • chM d (1, a) + t • chM d (1, b) := by
        rw [← map_smul, ← map_smul, ← map_add]; congr 1; exact Prod.ext (by simp [hst]) rfl
      show 0 ≤ h φ ⬝ᵥ chM d (1, s • a + t • b)
      rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul]; exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
    refine convexHull_min ?_ cv hz
    rintro _ ⟨i, rfl⟩
    have := P.nn φ i
    rw [hw, dotProduct_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this (c0 i)
  · intro hz
    obtain ⟨t, t0, ht⟩ := P.comp _ hz
    have e : ((1, z) : Eh d) = ∑ i, (t i * c i) • ((1, x i) : Eh d) := (chM d).injective (by
      rw [ht, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hw, smul_smul, map_smul])
    have e1 : ∑ i, t i * c i = 1 := by have := congrArg Prod.fst e; simpa [Prod.fst_sum] using this.symm
    have e2 : z = ∑ i, (t i * c i) • x i := by have := congrArg Prod.snd e; simpa [Prod.snd_sum] using this
    rw [e2]; exact (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (t0 i) (c0 i).le) e1 fun i _ => subset_convexHull _ _ ⟨i, rfl⟩

/-- a compact set given by finitely many linear inequalities is the convex hull of finitely many points -/
theorem hull_of_compact {ι : Type} [Finite ι] {K : Set (Fin d → ℝ)} (hK : IsCompact K) (f : ι → Eh d →ₗ[ℝ] ℝ) (hf : K = {z | ∀ i, 0 ≤ f i (1, z)}) : ∃ F : Finset (Fin d → ℝ), K = convexHull ℝ (F : Set (Fin d → ℝ)) := by
  have aff : ∀ i (a b : Fin d → ℝ) (s t : ℝ), s + t = 1 → f i (1, s • a + t • b) = s * f i (1, a) + t * f i (1, b) := fun i a b s t hst => by
    have e : ((1, s • a + t • b) : Eh d) = s • (1, a) + t • (1, b) := Prod.ext (by simp [hst]) rfl
    rw [e, map_add, map_smul, map_smul]; rfl
  have cv : Convex ℝ K := by
    rw [hf]; intro a ha b hb s t hs ht hst i
    rw [aff i a b s t hst]; exact add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i))
  have fin : (K.extremePoints ℝ).Finite := by
    refine Set.Finite.of_finite_image (f := fun z => {i | f i (1, z) = 0}) (Set.toFinite _) ?_
    intro z hz z' hz' h
    have mz := (mem_extremePoints_iff_left.1 hz).1
    have mz' := (mem_extremePoints_iff_left.1 hz').1
    have ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 ≤ f i (1, (1 + t) • z + (-t) • z') := by
      refine Filter.eventually_all.2 fun i => ?_
      simp only [fun t : ℝ => aff i z z' (1 + t) (-t) (by ring)]
      by_cases q : f i (1, z) = 0
      · have q' : f i (1, z') = 0 := by
          have k : {i | f i (1, z) = 0} = {i | f i (1, z') = 0} := h
          have : i ∈ {i | f i (1, z') = 0} := k ▸ q
          exact this
        simp [q, q']
      · have p : 0 < f i (1, z) := lt_of_le_of_ne (by rw [hf] at mz; exact mz i) (Ne.symm q)
        have c : Continuous fun t : ℝ => (1 + t) * f i (1, z) + -t * f i (1, z') := by fun_prop
        exact ((c.tendsto 0).eventually (lt_mem_nhds (by simpa using p))).filter_mono nhdsWithin_le_nhds |>.mono fun t ht => ht.le
    obtain ⟨t, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
    have t0 : (0 : ℝ) < t := h2
    have k := (mem_extremePoints_iff_left.1 hz).2 z' mz' ((1 + t) • z + (-t) • z') (by rw [hf]; exact h1) ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, by
      have : (1 + t) ≠ 0 := by positivity
      funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring⟩
    exact k.symm
  refine ⟨fin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have := closure_convexHull_extremePoints hK cv
  rw [(Set.Finite.isClosed_convexHull (𝕜 := ℝ) fin).closure_eq] at this
  exact this.symm

theorem dot_cont (b : EV (d + 1)) : Continuous fun z : Fin d → ℝ => b ⬝ᵥ chM d (1, z) := by
  have c1 : Continuous (chM d) := (chM d).toLinearMap.continuous_of_finiteDimensional
  have c2 : Continuous fun w : EV (d + 1) => b ⬝ᵥ w := by unfold dotProduct; fun_prop
  exact c2.comp (c1.comp (by fun_prop))

/-- a cell on which the form 1 is positive also at infinity is compact -/
theorem cell_compact {ι : Type} (B : EV (d + 1)) (A : ι → EV (d + 1)) (h : ∀ z, z ≠ 0 → B ⬝ᵥ z ≤ 0 → (∀ i, 0 ≤ A i ⬝ᵥ z) → 0 < z 0) :
    IsCompact {z : Fin d → ℝ | B ⬝ᵥ chM d (1, z) ≤ 0 ∧ ∀ i, 0 ≤ A i ⬝ᵥ chM d (1, z)} := by
  have cd : ∀ b : EV (d + 1), Continuous fun w : EV (d + 1) => b ⬝ᵥ w := fun b => by unfold dotProduct; fun_prop
  let N : Set (EV (d + 1)) := {w | B ⬝ᵥ w ≤ 0 ∧ ∀ i, 0 ≤ A i ⬝ᵥ w} ∩ Metric.sphere 0 1
  have cN : IsCompact N := by
    refine (isCompact_sphere (0 : EV (d + 1)) 1).inter_left ?_
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le (cd B) continuous_const).inter (isClosed_iInter fun i => isClosed_le continuous_const (cd (A i)))
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ N, c ≤ w 0 := by
    rcases N.eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun w hw => by rw [e] at hw; exact hw.elim⟩
    · obtain ⟨w, hw, k⟩ := cN.exists_isMinOn ne (continuous_apply (0 : Fin (d + 1))).continuousOn
      have w0 : w ≠ 0 := fun q => by have := hw.2; rw [q] at this; simp at this
      exact ⟨w 0, h w w0 hw.1.1 hw.1.2, fun w' hw' => k hw'⟩
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1 / c)).subset fun z hz => ?_)
  · rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le (dot_cont B) continuous_const).inter (isClosed_iInter fun i => isClosed_le continuous_const (dot_cont (A i)))
  · let w : EV (d + 1) := chM d (1, z)
    have w1 : w 0 = 1 := rfl
    have wn : 0 < ‖w‖ := norm_pos_iff.2 fun q => by have := congrFun q 0; rw [w1] at this; exact one_ne_zero this
    have mem : (‖w‖⁻¹ • w) ∈ N := by
      refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
      · rw [dotProduct_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 wn.le) hz.1
      · rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 wn.le) (hz.2 i)
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ wn.ne']
    have k := hc _ mem
    have k : c ≤ ‖w‖⁻¹ * 1 := k
    rw [mul_one] at k
    have k' : ‖w‖ ≤ 1 / c := by rw [one_div]; exact (le_inv_comm₀ c0 wn).1 k
    rw [mem_closedBall_zero_iff]
    refine le_trans ?_ k'
    exact (pi_norm_le_iff_of_nonneg wn.le).2 fun j => norm_le_pi_norm w j.succ

/-- polytopes with the same facets have the same faces -/
theorem comb_of_facets {U : Type} [Finite U] {x x' : U → Fin (d + 1) → ℝ} (P : IsPolytope x) (P' : IsPolytope x') (h : ∀ F, IsFacet x F ↔ IsFacet x' F) : IsCombIso x x' (Equiv.refl U) := by
  have := Fintype.ofFinite U
  have half : ∀ {x x' : U → Fin (d + 1) → ℝ}, IsPolytope x' → (∀ F, IsFacet x F ↔ IsFacet x' F) → ∀ Z, IsFace x Z → IsFace x' Z := fun {x x'} P' hF Z h => by
    have hz := (PT4.GConv.isFace_vf _ _).1 h
    refine (PT4.GConv.isFace_vf _ _).2 ⟨∑ F : Set U, if IsFacet x' F ∧ Z ⊆ F then HF x' F else 0, fun i hi => ?_, fun i hi => ?_⟩
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun F _ => ?_
      split_ifs with q; exacts [(HF_form P' q.1).1 i (q.2 hi), rfl]
    · obtain ⟨F, F1, F2⟩ := PT4.GConv.fac_sep _ Z hz i hi
      rw [LinearMap.sum_apply]
      refine Finset.sum_pos' (fun F _ => ?_) ⟨F.1, Finset.mem_univ _, ?_⟩
      · split_ifs with q; exacts [HF_nonneg P' q.1 i, le_rfl]
      · have fF : IsFacet x' F.1 := (hF _).1 F.2
        rw [ite_eq_left ⟨fF, F1⟩]; exact (HF_form P' fF).2 i F2
  intro Z
  rw [Equiv.coe_refl, Set.image_id]
  exact ⟨half P' h Z, half P (fun F => (h F).symm) Z⟩

open MarkedFacets.LargeLayouts in
/-- a star in other coordinates and with other names of the forms -/
theorem star_transport {I I' : Type} (e : I' ≃ I) (L : Eh (d + 1) ≃ₗ[ℝ] EV (d + 2)) {h : EV (d + 2)} {p : I → EV (d + 2)} (S : IsStar d (form h) fun i => form (p i)) {h' : Dual ℝ (Eh (d + 1))} {p' : I' → Dual ℝ (Eh (d + 1))}
    (hh : ∀ z, h' z = h ⬝ᵥ L z) (hp : ∀ i z, p' i z = p (e i) ⬝ᵥ L z) : IsStar d h' p' := by
  obtain ⟨fr, ⟨U, fU, x, gen, cone, card⟩, u, u1, u2⟩ := S
  have hp2 : ∀ i z, p' (e.symm i) z = p i ⬝ᵥ L z := fun i z => by rw [hp, Equiv.apply_symm_apply]
  refine ⟨by rw [LinearEquiv.finrank_eq L]; exact fr, ⟨U, fU, fun a => L.symm (x a), fun z => ?_, ?_, fun a => ?_⟩, L.symm u, ?_, fun i => ?_⟩
  · have k := gen (L z)
    have a1 : (h' z = 0 ∧ ∀ i, 0 ≤ p' i z) ↔ (form h (L z) = 0 ∧ ∀ i, 0 ≤ form (p i) (L z)) := by
      rw [hh]; refine and_congr Iff.rfl ⟨fun q i => by have := q (e.symm i); rwa [hp2] at this, fun q i => by rw [hp]; exact q (e i)⟩
    rw [a1, k]
    refine exists_congr fun c => and_congr Iff.rfl ?_
    rw [← LinearEquiv.eq_symm_apply, map_sum]; simp only [map_smul]
  · have C1 := cone.pushf (G := fun i => p' (e.symm i)) L.symm.toLinearMap L.symm.injective (k := fun _ => 1) (fun _ => one_pos) fun i y => by
      show p' (e.symm i) (L.symm y) = 1 * (p i ⬝ᵥ y)
      rw [hp2, LinearEquiv.apply_symm_apply, one_mul]
    obtain ⟨v, T, b1, b2, b3, b4, b5, b6⟩ := C1
    have re : ∀ φ : I', p' (e.symm (e φ)) = p' φ := fun φ => congrArg p' (Equiv.symm_apply_apply e φ)
    refine ⟨v, T, b1, b2, b3, fun φ a => ?_, fun Z => (b5 Z).trans ⟨fun ⟨φ, k⟩ => ⟨e.symm φ, k⟩, fun ⟨φ, k⟩ => ⟨e φ, ?_⟩⟩, fun φ φ' k => ?_⟩
    · have := b4 (e φ) a; dsimp only at this; rw [re] at this; exact this
    · dsimp only; rw [re]; exact k
    · refine e.injective (b6 _ _ ?_)
      dsimp only; rw [re, re]; exact k
  · have k : {i | form (p i) (x a) = 0} = e '' {i | p' i (L.symm (x a)) = 0} := by
      ext i; constructor
      · intro hi
        exact ⟨e.symm i, by show p' (e.symm i) (L.symm (x a)) = 0; rw [hp2, LinearEquiv.apply_symm_apply]; exact hi, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨j, hj, rfl⟩
        have hj : p' j (L.symm (x a)) = 0 := hj
        rw [hp, LinearEquiv.apply_symm_apply] at hj; exact hj
    have c := card a
    dsimp only at c
    rw [k, Set.ncard_image_of_injective _ e.injective] at c; exact c
  · rw [hh, LinearEquiv.apply_symm_apply]; exact u1
  · rw [hp, LinearEquiv.apply_symm_apply]; exact u2 _
end


/-! ## 3. Lemma 3.4 for a `G`-carrier -/

section
open NamelessShapes.Remarks (KK UU)
open MarkedFacets.LargeLayouts
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
attribute [local instance] DatX.fQ DatX.fP DatX.fI DatX.fW

/-- The names of all facet forms of `X_y` and of all cuts. -/
def AllForms (D : CutData G X V0) : Set (FN D) := {p | match p with
  | .inl Z => Fc X Z
  | .inr q => ∃ v w, Eg X V0 v w ∧ q.1 = s(v, w)}

theorem all_ν (T : DatX ρ X V0) (p : FN T.D) : p ∈ AllForms T.D ↔ ∃ i, T.ν i = p := by
  constructor
  · rcases p with Z | ⟨l, r⟩
    · intro h; exact T.νF ⟨Z, h⟩
    · rintro ⟨v, w, e, h⟩
      dsimp only at h
      obtain ⟨u, hu⟩ := (T.φr v).1 e.1
      have : (.inr ⟨l, r⟩ : FN T.D) ∈ IN T.D (T.φ u) := ⟨by dsimp only; rw [hu, h]; exact Sym2.mem_mk_left _ _, v, w, e, h⟩
      obtain ⟨i, hi⟩ := (T.hI u _).1 this
      exact ⟨_, hi⟩
  · rintro ⟨i, rfl⟩
    rcases T.νc i with ⟨v, h⟩ | ⟨F, h⟩
    · generalize T.ν i = p at h
      rcases p with Z | ⟨l, r⟩
      · exact h.1
      · exact h.2
    · rw [h]; exact F.2

/-- **The claims (a) and (b) of Lemma 3.4** for the cuts `D` and the integer `ω`. -/
def ClaimsAB (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω : ℕ) : Prop :=
      -- (a) the polytope `K_y`
      (∃ (N : Type) (_ : Fintype N) (pt : N → V) (x : Basic E0 H0 → {a : V // a ∉ V0} ⊕ N → Fin (m + 1) → ℝ),
        (∀ y, IsPolytope (x y) ∧ convexHull ℝ (Set.range (x y)) = KK ρ D ω y) ∧
        (∀ y y', IsCombIso (x y) (x y') (Equiv.refl _)) ∧
        (∀ y a, x y (.inl a) = X y a.1) ∧
        (∀ i, pt i ∈ V0) ∧ (∀ y, ∀ v ∈ V0, ∀ j, hv D ω v y (1, x y j) = 0 ↔ ∃ i, j = .inr i ∧ pt i = v) ∧
        ∀ y, ∀ v ∈ V0, IsFacet (x y) {j | hv D ω v y (1, x y j) = 0}) ∧
      (∀ y, ∀ a, a ∉ V0 → ∀ᶠ z in nhds (X y a), (z ∈ KK ρ D ω y ↔ z ∈ convexHull ℝ (Set.range (X y)))) ∧
      -- (a) the polytopes `P_v` and `U_v[y]`; (b) the families of stars
      (∀ y, ∀ v ∈ V0, IsStar m (hv D ω v y) fun p : IN D v => fm ρ D p.1 y) ∧
      (∀ y, ∀ v ∈ V0, (∃ F : Finset (Fin (m + 1) → ℝ), UU ρ D ω v y = convexHull ℝ (F : Set (Fin (m + 1) → ℝ))) ∧ (interior (UU ρ D ω v y)).Nonempty ∧
        UU ρ D ω v y ∩ KK ρ D ω y = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        {z | hv D ω v y (1, z) = 0 ∧ ∀ p ∈ IN D v, 0 ≤ fm ρ D p y (1, z)} = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        ∀ z ∈ UU ρ D ω v y, (∀ p ∈ AllForms D, p ∉ IN D v → 0 < fm ρ D p y (1, z)) ∧ ∀ v' ∈ V0, v' ≠ v → 0 < hv D ω v' y (1, z)) ∧
      (∀ y, V0.PairwiseDisjoint fun v => UU ρ D ω v y) ∧
      -- (b)
      ∀ v ∈ V0, ∀ N, Nonempty (Hosts (Basic E0 H0) (hv D ω v) (fun (p : IN D v) y => fm ρ D p.1 y) N)

/-- The claims hold for the cuts of each choice `T`. -/
theorem claimsAB_of (hm3 : 3 ≤ m) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (T : DatX ρ X V0) (St : ∀ y v, PT4.Dm.Star (T.B y v) fun i => T.A y (T.r v i))
    (hT : ∃ Z : T.P → (Σ v, T.W v) → Prop, ∀ y p q, T.A y p ⬝ᵥ T.xx y q.1 q.2 = 0 ↔ Z p q) : ClaimsAB ρ T.D 40 := by
  obtain ⟨Z, hZ⟩ := hT
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  -- the forms
  have ch : ∀ z : Fin (m + 1) → ℝ, chM (m + 1) (1, z) 0 = 1 := fun z => rfl
  have cn : ∀ z : Fin (m + 1) → ℝ, chM (m + 1) (1, z) ≠ 0 := fun z q => by have := congrFun q 0; rw [ch] at this; exact one_ne_zero this
  have UUe : ∀ y v, UU ρ T.D 40 (T.φ v) y = {z | T.B y v ⬝ᵥ chM (m + 1) (1, z) ≤ 0 ∧ ∀ i, 0 ≤ T.A y (T.r v i) ⬝ᵥ chM (m + 1) (1, z)} := fun y v => by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← T.hB]; exact h1, fun i => by rw [← T.hA]; exact h2 _ ((T.hI v _).2 ⟨i, rfl⟩)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [T.hB]; exact h1, fun p hp => ?_⟩
      obtain ⟨i, rfl⟩ := (T.hI v p).1 hp
      rw [T.hA]; exact h2 i
  -- `X_y` by its facet forms
  have XX : ∀ y (z : Fin (m + 1) → ℝ), z ∈ convexHull ℝ (Set.range (X y)) ↔ ∀ F : Fa X, 0 ≤ HF (X y) F.1 (1, z) := fun y z => by
    have := hull_iff (Gl.pol_HF (C.poly y)) (c := fun _ => 1) (fun _ => one_pos) (fun i => (one_smul ℝ _).symm) z
    rw [this]
    constructor
    · intro h F; have := h ⟨F.1, F.2 y⟩; rwa [ve_dot] at this
    · intro h F
      rw [ve_dot]
      exact h ⟨F.1, fun y' => by 
        have e : ∀ Z, IsFace (X y) Z ↔ IsFace (X y') Z := fun Z => by have := C.lat y y' Z; rwa [Equiv.coe_refl, Set.image_id] at this
        obtain ⟨a1, a2, a3⟩ := F.2
        exact ⟨(e _).1 a1, a2, fun Z' h1 h2 => a3 Z' ((e _).2 h1) h2⟩⟩
  have KKe : ∀ y (z : Fin (m + 1) → ℝ), z ∈ KK ρ T.D 40 y ↔ ∀ φ, 0 ≤ Sum.elim (T.A y) (T.B y) φ ⬝ᵥ chM (m + 1) (1, z) := fun y z => by
    constructor
    · rintro ⟨h1, h2, h3⟩ (p | v)
      · show 0 ≤ T.A y p ⬝ᵥ _
        rw [← T.hA]
        have := (all_ν T (T.ν p)).2 ⟨p, rfl⟩
        generalize T.ν p = q at this
        rcases q with W | ⟨l, r⟩
        · exact (XX y z).1 h1 ⟨W, this⟩
        · obtain ⟨v, w, e, q⟩ := this
          dsimp only at q
          subst q
          exact h2 v w e r
      · show 0 ≤ T.B y v ⬝ᵥ _
        rw [← T.hB]; exact h3 _ ((T.φr _).2 ⟨v, rfl⟩)
    · intro h
      have hA : ∀ p ∈ AllForms T.D, 0 ≤ fm ρ T.D p y (1, z) := fun p hp => by
        obtain ⟨i, rfl⟩ := (all_ν T p).1 hp
        rw [T.hA]; exact h (.inl i)
      refine ⟨(XX y z).2 fun F => hA (.inl F.1) F.2, fun v w e r => hA (.inr ⟨s(v, w), r⟩) ⟨v, w, e, rfl⟩, fun v hv => ?_⟩
      obtain ⟨u, rfl⟩ := (T.φr v).1 hv
      rw [T.hB]; exact h (.inr u)
  -- the new vertices
  have xn : ∀ y v a, T.xx y v a ≠ 0 := fun y v a q => by
    obtain ⟨l, hl⟩ := (T.polK y).pos
    have := hl (.inr ⟨v, a⟩)
    have e : xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) (.inr ⟨v, a⟩) = 0 := q
    rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have xU : ∀ y v a, 0 < T.xx y v a 0 ∧ (∀ p, (∀ i, T.r v i ≠ p) → 0 < T.A y p ⬝ᵥ T.xx y v a) ∧ ∀ v', v' ≠ v → 0 < T.B y v' ⬝ᵥ T.xx y v a := fun y v a =>
    T.hU y v _ (xn y v a) (T.tB2 y v a).le fun i => (T.polK y).nn (.inl (T.r v i)) (.inr ⟨v, a⟩)
  let x : Basic E0 H0 → Au V0 ⊕ (Σ v, T.W v) → Fin (m + 1) → ℝ := fun y => Sum.elim (fun a => X y a.1) fun q k => T.xx y q.1 q.2 k.succ / T.xx y q.1 q.2 0
  let c : Basic E0 H0 → Au V0 ⊕ (Σ v, T.W v) → ℝ := fun y => Sum.elim (fun _ => 1) fun q => T.xx y q.1 q.2 0
  have c0 : ∀ y i, 0 < c y i := fun y i => by rcases i with a | ⟨v, a⟩; exacts [one_pos, (xU y v a).1]
  have hx : ∀ y i, xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) i = c y i • chM (m + 1) (hom (x y) i) := fun y i => by
    rcases i with a | ⟨v, a⟩
    · exact (one_smul ℝ _).symm
    · funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · exact (mul_one _).symm
      · exact (mul_div_cancel₀ _ (xU y v a).1.ne').symm
  have cht : ∀ y, PT4.Du.Cht (xK (fun b : Au V0 => hm (X y) b.1) (T.xx y)) (x y) := fun y => ⟨chM (m + 1), fun i => (c y i)⁻¹, fun i => ⟨inv_pos.2 (c0 y i), by
    rw [hx, smul_smul, inv_mul_cancel₀ (c0 y i).ne', one_smul]⟩⟩
  have val : ∀ y (φ : EV (m + 2)) i, φ ⬝ᵥ xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) i = c y i * (φ ⬝ᵥ chM (m + 1) (1, x y i)) := fun y φ i => by rw [hx, dotProduct_smul]; rfl
  -- the table
  have tab : ∀ φ i, ∃ q : Prop, ∀ y, Sum.elim (T.A y) (T.B y) φ ⬝ᵥ xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) i = 0 ↔ q := by
    rintro (p | v) (b | ⟨v', a⟩)
    · refine ⟨∃ F : Fa X, T.ν p = .inl F.1 ∧ b.1 ∈ F.1, fun y => ⟨fun h => ?_, fun ⟨F, h1, h2⟩ => ?_⟩⟩
      · obtain ⟨F, hF⟩ := T.tA y p b h
        refine ⟨F, hF, ?_⟩
        by_contra k
        have : fm ρ T.D (T.ν p) y (hom (X y) b.1) = 0 := by rw [T.hA]; exact h
        rw [hF] at this
        exact ((HF_form (C.poly y) (F.2 y)).2 _ k).ne' this
      · have : fm ρ T.D (T.ν p) y (hom (X y) b.1) = 0 := by rw [h1]; exact (HF_form (C.poly y) (F.2 y)).1 _ h2
        rw [T.hA] at this; exact this
    · exact ⟨Z p ⟨v', a⟩, fun y => hZ y p ⟨v', a⟩⟩
    · exact ⟨False, fun y => iff_of_false (T.tB1 y v b) id⟩
    · refine ⟨v = v', fun y => ⟨fun h => ?_, ?_⟩⟩
      · by_contra k; exact ((xU y v' a).2.2 v k).ne' h
      · rintro rfl; exact T.tB2 y v a
  have poly : ∀ y, IsPolytope (x y) := fun y => (T.polK y).dc.poly (cht y)
  refine ⟨⟨Σ v, T.W v, inferInstance, fun q => T.φ q.1, x, fun y => ⟨poly y, ?_⟩, fun y y' => comb_of_facets (poly y) (poly y') fun F => ?_, fun y a => rfl, fun q => (T.φr _).2 ⟨_, rfl⟩, fun y v hm0 j => ?_, fun y v hm0 => ?_⟩, fun y a ha => ?_, fun y v hm0 => ?_, fun y v hm0 => ?_, fun y v hm0 v' hm' ne => ?_, fun v hm0 N => ?_⟩
  · ext z; rw [hull_iff (T.polK y) (c0 y) (hx y), KKe]
  · rw [(T.polK y).dc.facets (cht y), (T.polK y').dc.facets (cht y')]
    refine exists_congr fun φ => ?_
    rw [show {i | Sum.elim (T.A y) (T.B y) φ ⬝ᵥ xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) i = 0} = {i | Sum.elim (T.A y') (T.B y') φ ⬝ᵥ xK (fun b : Au V0 => hm (X y') b.1) (T.xx y') i = 0} from Set.ext fun i => by
      obtain ⟨q, hq⟩ := tab φ i; exact (hq y).trans (hq y').symm]
  · obtain ⟨u, rfl⟩ := (T.φr v).1 hm0
    have e : hv T.D 40 (T.φ u) y (1, x y j) = 0 ↔ T.B y u ⬝ᵥ xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) j = 0 := by
      rw [val, T.hB, mul_eq_zero, or_iff_right (c0 y j).ne']
    rw [e]
    rcases j with b | ⟨v', a⟩
    · exact iff_of_false (T.tB1 y u b) fun ⟨i, h, _⟩ => by cases h
    · constructor
      · intro h
        refine ⟨⟨v', a⟩, rfl, ?_⟩
        by_contra k; exact ((xU y v' a).2.2 u fun q => k (by rw [q])).ne' h
      · rintro ⟨⟨w, a'⟩, h1, h2⟩
        obtain rfl : u = v' := by rw [← T.φi h2]; exact (congrArg Sigma.fst (Sum.inr.inj h1)).symm
        exact T.tB2 y u a
  · obtain ⟨u, rfl⟩ := (T.φr v).1 hm0
    rw [(T.polK y).dc.facets (cht y)]
    refine ⟨.inr u, Set.ext fun j => ?_⟩
    show T.B y u ⬝ᵥ xK (fun b : Au V0 => hm (X y) b.1) (T.xx y) j = 0 ↔ hv T.D 40 (T.φ u) y (1, x y j) = 0
    rw [val, T.hB, mul_eq_zero, or_iff_right (c0 y j).ne']
  · -- near an old vertex
    have ev : ∀ φ, (∀ F : Fa X, ∀ p, φ = .inl p → T.ν p ≠ .inl F.1) → ∀ᶠ z in nhds (X y a), 0 < Sum.elim (T.A y) (T.B y) φ ⬝ᵥ chM (m + 1) (1, z) := fun φ hφ => by
      refine ((dot_cont _).tendsto (X y a)).eventually (lt_mem_nhds ?_)
      refine lt_of_le_of_ne ((T.polK y).nn φ (.inl ⟨a, ha⟩)) (Ne.symm ?_)
      rcases φ with p | v
      · intro h; obtain ⟨F, hF⟩ := T.tA y p ⟨a, ha⟩ h; exact hφ F p rfl hF
      · exact T.tB1 y v ⟨a, ha⟩
    have ev2 : ∀ᶠ z in nhds (X y a), ∀ φ, (∀ F : Fa X, ∀ p, φ = .inl p → T.ν p ≠ .inl F.1) → 0 < Sum.elim (T.A y) (T.B y) φ ⬝ᵥ chM (m + 1) (1, z) :=
      Filter.eventually_all.2 fun φ => by
        by_cases q : ∀ F : Fa X, ∀ p, φ = .inl p → T.ν p ≠ .inl F.1
        · exact (ev φ q).mono fun z h _ => h
        · exact Filter.Eventually.of_forall fun z h => absurd h q
    refine ev2.mono fun z hz => ⟨fun h => h.1, fun h => (KKe y z).2 fun φ => ?_⟩
    by_cases q : ∀ F : Fa X, ∀ p, φ = .inl p → T.ν p ≠ .inl F.1
    · exact (hz φ q).le
    · push Not at q
      obtain ⟨F, p, rfl, hF⟩ := q
      show 0 ≤ T.A y p ⬝ᵥ _
      rw [← T.hA, hF]; exact (XX y z).1 h F
  · obtain ⟨u, rfl⟩ := (T.φr v).1 hm0
    let J : T.I u → IN T.D (T.φ u) := fun i => ⟨T.ν (T.r u i), (T.hI u _).2 ⟨i, rfl⟩⟩
    have Jb : Function.Bijective J := ⟨fun i j h => T.ri u (T.νi (congrArg Subtype.val h)), fun p => by obtain ⟨i, hi⟩ := (T.hI u p.1).1 p.2; exact ⟨i, Subtype.ext hi⟩⟩
    refine star_transport (Equiv.ofBijective J Jb).symm (chM (m + 1)) (star_isStar (by omega) (St y u)) (T.hB u y) fun p z => ?_
    obtain ⟨i, rfl⟩ := (Equiv.ofBijective J Jb).surjective p
    rw [Equiv.symm_apply_apply]; exact T.hA _ _ _
  · obtain ⟨u, rfl⟩ := (T.φr v).1 hm0
    refine ⟨?_, ?_, ?_, ?_, fun z hz => ?_⟩
    · refine hull_of_compact (ι := Option (T.I u)) (by rw [UUe]; exact cell_compact _ _ fun z z0 h1 h2 => (T.hU y u z z0 h1 h2).1) (fun o => o.elim (-hv T.D 40 (T.φ u) y) fun i => fm ρ T.D (T.ν (T.r u i)) y) ?_
      rw [UUe]; ext z; constructor
      · rintro ⟨h1, h2⟩ (_ | i)
        · show 0 ≤ -(hv T.D 40 (T.φ u) y (1, z)); rw [T.hB]; exact neg_nonneg.2 h1
        · show 0 ≤ fm ρ T.D (T.ν (T.r u i)) y (1, z); rw [T.hA]; exact h2 i
      · intro h
        have k0 : 0 ≤ -(hv T.D 40 (T.φ u) y (1, z)) := h none
        rw [T.hB] at k0
        refine ⟨neg_nonneg.1 k0, fun i => ?_⟩
        have k1 : 0 ≤ fm ρ T.D (T.ν (T.r u i)) y (1, z) := h (some i)
        rw [T.hA] at k1; exact k1
    · obtain ⟨w, w1, w2⟩ := (St y u).up
      have wn : w ≠ 0 := fun q => by rw [q, dotProduct_zero] at w1; exact lt_irrefl _ w1
      have w0 := (T.hU y u w wn w1.le fun i => (w2 i).le).1
      let z : Fin (m + 1) → ℝ := fun k => w k.succ / w 0
      have e : w = w 0 • chM (m + 1) (1, z) := by
        funext k; refine Fin.cases ?_ (fun k => ?_) k
        · exact (mul_one _).symm
        · exact (mul_div_cancel₀ _ w0.ne').symm
      have op : IsOpen {z : Fin (m + 1) → ℝ | T.B y u ⬝ᵥ chM (m + 1) (1, z) < 0 ∧ ∀ i, 0 < T.A y (T.r u i) ⬝ᵥ chM (m + 1) (1, z)} := by
        rw [Set.ofPred_and, Set.ofPred_forall]
        exact (isOpen_lt (dot_cont _) continuous_const).inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (dot_cont _))
      refine ⟨z, mem_interior.2 ⟨_, fun z' hz' => ?_, op, ?_, fun i => ?_⟩⟩
      · rw [UUe]; exact ⟨hz'.1.le, fun i => (hz'.2 i).le⟩
      · rw [e, dotProduct_smul, smul_eq_mul] at w1
        exact neg_of_mul_neg_right w1 w0.le
      · have := w2 i
        rw [e, dotProduct_smul, smul_eq_mul] at this
        exact pos_of_mul_pos_right this w0.le
    · ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, le_antisymm h1.1 (h2.2.2 _ hm0)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rw [UUe]; exact ⟨by rw [← T.hB]; exact h2.le, fun i => (KKe y z).1 h1 (.inl _)⟩
    · ext z; constructor
      · rintro ⟨h1, h2⟩
        have hz : z ∈ UU ρ T.D 40 (T.φ u) y := ⟨h1.le, h2⟩
        rw [UUe] at hz
        obtain ⟨-, k2, k3⟩ := T.hU y u _ (cn z) hz.1 hz.2
        refine ⟨(KKe y z).2 ?_, h1⟩
        rintro (p | w)
        · by_cases q : ∃ i, T.r u i = p
          · obtain ⟨i, rfl⟩ := q; exact hz.2 i
          · exact (k2 p fun i e => q ⟨i, e⟩).le
        · by_cases q : w = u
          · subst q; show 0 ≤ T.B y w ⬝ᵥ _; rw [← T.hB, h1]
          · exact (k3 w q).le
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun p hp => ?_⟩
        obtain ⟨i, rfl⟩ := (T.hI u p).1 hp
        rw [T.hA]; exact (KKe y z).1 h1 (.inl _)
    · rw [UUe] at hz
      obtain ⟨-, h2, h3⟩ := T.hU y u _ (cn z) hz.1 hz.2
      refine ⟨fun p hp np => ?_, fun v' hm' ne => ?_⟩
      · obtain ⟨i, rfl⟩ := (all_ν T p).1 hp
        rw [T.hA]; exact h2 i fun j q => np ((T.hI u _).2 ⟨j, by rw [q]⟩)
      · obtain ⟨w, rfl⟩ := (T.φr v').1 hm'
        rw [T.hB]; exact h3 w fun q => ne (by rw [q])
  · obtain ⟨u, rfl⟩ := (T.φr v).1 hm0
    obtain ⟨u', rfl⟩ := (T.φr v').1 hm'
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have hz : z ∈ UU ρ T.D 40 (T.φ u) y := hz
    rw [UUe] at hz
    have h3 := (T.hU y u _ (cn z) hz.1 hz.2).2.2 u' fun q => ne (by rw [q])
    rw [← T.hB] at h3
    exact absurd hz'.1 (not_le.2 h3)
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    obtain ⟨u, hu⟩ := (T.φr v).1 hm0
    obtain ⟨Sr, K⟩ := NamelessShapes.LargeLayoutHosts.host_at T y0 u v hu
    obtain ⟨HN, -, h, -⟩ := K (max (Sr.L + 10) N) (le_max_left _ _)
    exact ⟨{ HN with many := (le_max_right _ _).trans (by rw [← Nat.card_eq_fintype_card]; exact h.le) }⟩

/-- **Lemma 3.4** for a `G`-carrier. -/
theorem lemma_3_4 (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) :
    ∃ (D : CutData G X V0) (ω : ℕ),
      -- (a) the polytope `K_y`
      (∃ (N : Type) (_ : Fintype N) (pt : N → V) (x : Basic E0 H0 → {a : V // a ∉ V0} ⊕ N → Fin (m + 1) → ℝ),
        (∀ y, IsPolytope (x y) ∧ convexHull ℝ (Set.range (x y)) = KK ρ D ω y) ∧
        (∀ y y', IsCombIso (x y) (x y') (Equiv.refl _)) ∧
        (∀ y a, x y (.inl a) = X y a.1) ∧
        (∀ i, pt i ∈ V0) ∧ (∀ y, ∀ v ∈ V0, ∀ j, hv D ω v y (1, x y j) = 0 ↔ ∃ i, j = .inr i ∧ pt i = v) ∧
        ∀ y, ∀ v ∈ V0, IsFacet (x y) {j | hv D ω v y (1, x y j) = 0}) ∧
      (∀ y, ∀ a, a ∉ V0 → ∀ᶠ z in nhds (X y a), (z ∈ KK ρ D ω y ↔ z ∈ convexHull ℝ (Set.range (X y)))) ∧
      -- (a) the polytopes `P_v` and `U_v[y]`; (b) the families of stars
      (∀ y, ∀ v ∈ V0, IsStar m (hv D ω v y) fun p : IN D v => fm ρ D p.1 y) ∧
      (∀ y, ∀ v ∈ V0, (∃ F : Finset (Fin (m + 1) → ℝ), UU ρ D ω v y = convexHull ℝ (F : Set (Fin (m + 1) → ℝ))) ∧ (interior (UU ρ D ω v y)).Nonempty ∧
        UU ρ D ω v y ∩ KK ρ D ω y = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        {z | hv D ω v y (1, z) = 0 ∧ ∀ p ∈ IN D v, 0 ≤ fm ρ D p y (1, z)} = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        ∀ z ∈ UU ρ D ω v y, (∀ p ∈ AllForms D, p ∉ IN D v → 0 < fm ρ D p y (1, z)) ∧ ∀ v' ∈ V0, v' ≠ v → 0 < hv D ω v' y (1, z)) ∧
      (∀ y, V0.PairwiseDisjoint fun v => UU ρ D ω v y) ∧
      -- (b)
      ∀ v ∈ V0, ∀ N, Nonempty (Hosts (Basic E0 H0) (hv D ω v) (fun (p : IN D v) y => fm ρ D p.1 y) N) := by
  obtain ⟨T, St, hZ⟩ := datX_table hm3 cl hne C nf hn ga
  exact ⟨T.D, 40, claimsAB_of hm3 hne C T St hZ⟩
end

end NamelessShapes.CarrierStars
end

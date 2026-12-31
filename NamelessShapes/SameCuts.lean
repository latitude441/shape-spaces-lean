/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.CarrierStars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. `cut_rational`. The library lemma `cut_ex` makes the cuts of the paper from a table T with one list of rows for each orbit of edges: the entry a^r_{l,H} is the entry of T in the row r at the number of the facet H among the d-1 facets that contain the chosen edge l, and 0 for the other sets H. So all entries are rational if T is rational. If H contains l, it has a number, and the entry is positive if the entries of T are positive. The number kappa is the given one.
2. `datX_full`. The star lemma `lem_starX` gives T with rational positive entries, a rational kappa and integers C, k. This is the choice of `CarrierStars.datX_table`, with 1. The coefficients of the forms: a facet form H[y] is a sum of determinants in the vertices of X_y, so its coefficients are regular; epsilon(y) = (C(1+|y|^2)^k)^(-1) is regular; the slopes are regular, also after an element of G; tau_l[y] has regular coefficients, because the two ends of l are different at each y. A cut is sum_H a^r_{l,H} H[y] - epsilon(y)(1 + kappa eta_r(y) tau_l[y]) with rational a^r_{l,H} and kappa, and h_v is sum_H H[y] - 40 epsilon(y). So their coefficients are regular.
3. `claimsAB_of` (in the file `CarrierStars`, where `lemma_3_4` also uses it). It works for each choice T of 2: K_y is the convex hull of the vertices of X_y outside V_0 and of the new vertices; one table without y says which vertex lies on which form; h_v = 0 with I_v >= 0 is a star; on U_v all other forms are positive; the hosts are those of the construction.
4. `largeHosts_of` (in the file `LargeLayoutHosts`, where `large_hosts_with_layout` also uses it). It works for each choice T: for large N replace the host at v_0 by the one of the construction. Its table has (L1) to (L8), and the number of the other facets of P has a bound that does not depend on N. The host and its table do not depend on the point y_0 at which P is studied, so the clauses on P_{y_0} hold at every point.
5. `one_choice`. Take one T by 2 and use 3 and 4 for it.

=== FIDELITY
Printed (Section 3.4): "Let kappa in (0,1) be rational and epsilon(y)=(C(1+|y|^2)^m)^{-1} with integers C,m. Both are chosen below." and: "there are for each R >= 4 vectors a^1,...,a^R in Q^{d-1} with positive entries [...] we choose vectors a^r_l, 1 <= r <= R, near such vectors, with the entries a^r_{l,H} indexed by the d-1 facets H that contain l."
Lean: `RationalCuts D`. `D.κ` and all `D.a p r Z` are rational, and the entries at the facets Z that contain the chosen edge are positive. 0 < kappa < 1, C > 0 and that C and k are natural numbers are in the definition of `CutData`; the printed m is `D.k`.
Printed (Lemma 3.4): "The integer omega, the vectors a^r_l, the number kappa and the function epsilon can be chosen such that the following holds. (a) K_y is a d-polytope, and its face lattice does not depend on y. Its vertices are the vertices of X_y outside V_0, near which K_y=X_y, and the vertices of the facets P_v=K_y ∩ {h_v=0}. The polytope P_v is simple, and its facets are given by exactly the forms in I_v. The U_v[y] are pairwise disjoint d-polytopes with U_v[y] ∩ K_y=P_v, and all facet forms and cuts that are not in I_v and all h_{v'}, v' ≠ v, are positive on U_v[y]. (b) For each v in V_0 the family sigma_v[y]=(h_v[y];I_v[y]), y in S, is a family of stars that has hosts for each N."
Lean: `ClaimsAB ρ D ω` is the conclusion of `CarrierStars.lemma_3_4`, clause for clause (see the fidelity statement of that module). `RegularCoefficients` is the condition of Section 2.4 on a family of stars, "a family of stars with regular coefficients over a basic set S": a form φ on ℝ × ℝ^d has the coefficients φ(1,0) and φ(0,e_k), and they are regular functions of y, for h_v and for each form in I_v. That each member is a star is the clause `IsStar` of `ClaimsAB`. `lemma_3_4_rational` puts the three together, for a G-carrier under the assumptions after the reductions of Section 3.2 (S closed, |gy| = |y|, regular action, no reflection of G with a fixed point on S).
Printed (Section 4.2, first paragraph): "Fix a vertex v_0 in V_0. For the other orbits of V_0 we choose the hosts first, in any way. [...] So there are numbers f, b and N_0 such that the family sigma_{v_0} has for each N_* >= N_0 hosts with a large layout with the numbers (N_*,b,f)."
Lean: `LargeHosts C D ω` is the conclusion of `LargeLayoutHosts.large_hosts_with_layout`, clause for clause, for given cuts and a given ω, with one improvement: the numbers f, k, N₀ and the hosts are chosen before the point y₀, as in the paper, and the last clause holds at every point y₀. The paper makes the choices of Lemma 3.4 once and uses them in Section 4. `one_choice` says this: one D and one ω have all the properties. For the second part the entries of the matrices of G must be regular on S (`ρr`), which Section 3.2 arranges. The dimension is d = r + 4.
Lean says more: f, k and N₀ exist for arbitrary other hosts. As in the module LargeLayoutHosts, one number k serves for the printed b of the layout and for the number of the other facets of P. In the proof ω is 40.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `lemma_3_4_rational` SAME: all of (a) and (b) for any G-carrier, with kappa rational in (0,1), rational vectors a^r_l with positive entries, epsilon of the printed form, an integer omega and regular coefficients of sigma_v; the hypotheses are those in force after Section 3.2.
* `one_choice` STRONGER: one choice of the cuts and one omega give all of Lemma 3.4 and the large hosts at v_0; also the glued polytope and Aut(P) = s(G) at each y_0. Its further hypothesis (the entries of the matrices of G are regular on S) holds in the paper by Section 3.2.
-/


section
open Module Matrix PT4.Ari
set_option linter.unusedSectionVars false

namespace NamelessShapes.SameCuts
open PL.N2 PL.N2.Gl
open PL.N2.St (xK FServedX lem_starX orbO)
open PT4.Dm (EV Pol fct)
open PT4.Fp (Reg)
open PT4.Fa (RQ rq_rat reg_rq)
open PT4.Gf (av)
open PT4.Jc (CombJ Edg capJ HstJ GeoJ Tb)
open PT4.Mf (chM hm)
open PT4.Syd (FServedG sh reg_single)
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical

/-! ## 1. The cuts, with their coefficients -/

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- The numbers of the cuts are rational: `κ` is rational, all entries of the vectors `a^r_l` are rational, and the entries `a^r_{l,H}`, `H ⊃ l`, are positive. (`C` and `k` in `ε(y) = (C(1+|y|²)^k)⁻¹` are natural numbers by the definition of
`CutData`, and `0 < κ < 1` is part of it.) -/
def RationalCuts (D : CutData G X V0) : Prop :=
  (∃ x : ℚ, D.κ = x) ∧ (∀ p r Z, ∃ x : ℚ, D.a p r Z = x) ∧
    ∀ v w, Eg X V0 v w → ∀ r Z, Fc X Z → (D.rep s(v, w)).1 ∈ Z → (D.rep s(v, w)).2 ∈ Z → 0 < D.a (D.rep s(v, w)) r Z

variable {L : Type} [Fintype L] [MulAction G L] {e0 e1 : L → V}

/-- The library lemma `cut_ex` with the rationality of the numbers of the cuts. -/
theorem cut_rational (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1)
    (h1 : ∀ l, Eg X V0 (e0 l) (e1 l)) (h2 : ∀ v w, Eg X V0 v w → ∃ l, s(v, w) = s(e0 l, e1 l)) (h3 : ∀ (g : G) l, s(e0 (g • l), e1 (g • l)) = s(g • e0 l, g • e1 l))
    (h4 : ∀ l l', s(e0 l, e1 l) = s(e0 l', e1 l') → l = l')
    {tri : L → Fin m → Fa X} (t1 : ∀ l (F : Fa X), (e0 l ∈ F.1 ∧ e1 l ∈ F.1) ↔ ∃ i, tri l i = F) (t2 : ∀ l, Function.Injective (tri l)) (t3 : ∀ (g : G) l i, (tri (g • l) i).1 = (g • ·) '' (tri l i).1)
    {μ : MulAction.orbitRel.Quotient G L → Type} [∀ o, Fintype (μ o)] (E : ∀ o, Fin 3 ⊕ μ o ≃ Idx n (turn G (Ro e0 e1 o)))
    (hE : ∀ o, ∀ a : Idx n (turn G (Ro e0 e1 o)) → ℝ, (∀ p q : Fin 3 ⊕ μ o, p ≠ .inl 0 → q ≠ .inl 0 → a (E o (.inl 0)) - 2 * a (E o p) + a (E o q) ≠ 0) → NonDeg _ a)
    (gl : L → G) (hg : ∀ l, gl l • (orbO G l).out = l) (σ : L → ℝ)
    (hσ : ∀ l, (gl l • e0 (orbO G l).out = e0 l ∧ gl l • e1 (orbO G l).out = e1 l ∧ σ l = 1) ∨ (gl l • e0 (orbO G l).out = e1 l ∧ gl l • e1 (orbO G l).out = e0 l ∧ σ l = -1))
    (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin m → ℝ) (hT : ∀ o p q i, p ≠ .inl 0 → q ≠ .inl 0 → Tb o (.inl 0) i - 2 * Tb o p i + Tb o q i ≠ 0)
    (hTq : ∀ o r i, 0 < Tb o r i ∧ ∃ x : ℚ, Tb o r i = x) (κ : ℝ) (κq : ∃ x : ℚ, κ = x) (κ0 : 0 < κ) (κ1 : κ < 1) (c k : ℕ) (c0 : 0 < c) :
    ∃ (D : CutData G X V0) (γ : ∀ l, Fin 3 ⊕ μ (orbO G l) ≃ Idx n (turn G (D.rep s(e0 l, e1 l)))), RationalCuts D ∧ (∀ y, D.ep y = ((c : ℝ) * (1 + nsq y.1) ^ k)⁻¹) ∧
      ∀ l r y z, D.Ec ρ s(e0 l, e1 l) (γ l r) y z = ∑ i, Tb (orbO G l) r i * HF (X y) (tri l i).1 z - D.ep y * (z.1 + κ * (σ l * slo _ (E (orbO G l) r) ((gl l)⁻¹ • y)) * ta (X y (e0 l)) (X y (e1 l)) z) := by
  let o0 : V × V := ⟨C.G4.choose, C.G4.choose⟩
  let lk : Sym2 V → Option L := fun e => if h : ∃ l, s(e0 l, e1 l) = e then some h.choose else none
  have lk1 : ∀ l, lk s(e0 l, e1 l) = some l := fun l => by
    have h : ∃ l', s(e0 l', e1 l') = s(e0 l, e1 l) := ⟨l, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h, h4 _ _ h.choose_spec]
  let R := Ro (G := G) e0 e1
  have Ri : ∀ o o', R o = R o' → o = o' := fun o o' h => by
    have := h4 o.out o'.out (by rw [show e0 o.out = e0 o'.out from congrArg Prod.fst h, show e1 o.out = e1 o'.out from congrArg Prod.snd h])
    rw [← orbO_out o, ← orbO_out o', this]
  let rep : Sym2 V → V × V := fun e => (lk e).elim o0 fun l => R (orbO G l)
  let mv : Sym2 V → G := fun e => (lk e).elim 1 gl
  have rep1 : ∀ l, rep s(e0 l, e1 l) = R (orbO G l) := fun l => by show (lk _).elim _ _ = _; rw [lk1]; rfl
  have mv1 : ∀ l, mv s(e0 l, e1 l) = gl l := fun l => by show (lk _).elim _ _ = _; rw [lk1]; rfl
  let aa : (p : V × V) → Idx n (turn G p) → Set V → ℝ := fun p r Z => if h : ∃ o, R o = p then
    ∑ i, if (tri h.choose.out i).1 = Z then Tb h.choose ((E h.choose).symm (cast (congrArg (fun p => Idx n (turn G p)) h.choose_spec.symm) r)) i else 0 else 0
  have aR : ∀ o r Z, aa (R o) r Z = ∑ i, if (tri o.out i).1 = Z then Tb o ((E o).symm r) i else 0 := fun o r Z => by
    have h : ∃ o', R o' = R o := ⟨o, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h]
    have key : ∀ o' (e : R o' = R o), (∑ i, if (tri o'.out i).1 = Z then Tb o' ((E o').symm (cast (congrArg (fun p => Idx n (turn G p)) e.symm) r)) i else 0) = ∑ i, if (tri o.out i).1 = Z then Tb o ((E o).symm r) i else 0 := fun o' e => by
      obtain rfl := Ri _ _ e; rfl
    exact key _ h.choose_spec
  let D : CutData G X V0 :=
    { rep := rep, mv := mv, a := aa, κ := κ, κ0 := κ0, κ1 := κ1, C := c, C0 := c0, k := k
      edge := fun v w e => by obtain ⟨l, hl⟩ := h2 v w e; rw [hl, rep1]; exact h1 _
      mv_rep := fun v w e => by
        obtain ⟨l, hl⟩ := h2 v w e; rw [hl, rep1, mv1]
        show s(gl l • e0 _, gl l • e1 _) = _
        rw [← h3, hg]
      orbit := fun v w e g => by
        obtain ⟨l, hl⟩ := h2 v w e
        have : s(g • v, g • w) = s(e0 (g • l), e1 (g • l)) := by rw [h3]; have := congrArg (Sym2.map (g • ·)) hl; simpa using this
        rw [this, hl, rep1, rep1, orbO_smul]
      eqB := fun v w e Z hZ => by
        obtain ⟨l, hl⟩ := h2 v w e
        rw [hl]
        have key : ∀ p, p = R (orbO G l) → p.1 ∈ Z → p.2 ∈ Z → NonDeg (turn G p) fun r => aa p r Z := by
          rintro _ rfl a b
          obtain ⟨i, hi⟩ := (t1 _ ⟨Z, hZ⟩).1 ⟨a, b⟩
          refine hE _ _ fun p q hp hq => ?_
          have v : ∀ x, aa (R (orbO G l)) (E (orbO G l) x) Z = Tb (orbO G l) x i := fun x => by
            rw [aR, Finset.sum_eq_single i, Equiv.symm_apply_apply, ite_eq_left (congrArg Subtype.val hi)]
            · intro j _ hj; exact ite_eq_right fun k => hj (t2 _ (Subtype.ext (k.trans (congrArg Subtype.val hi).symm)))
            · exact fun k => absurd (Finset.mem_univ i) k
          rw [v, v, v]; exact hT _ p q i hp hq
        exact key _ (rep1 l) }
  have e1' : ∀ l, R (orbO G l) = D.rep s(e0 l, e1 l) := fun l => (rep1 l).symm
  refine ⟨D, fun l => (E (orbO G l)).trans (Equiv.cast (congrArg (fun p => Idx n (turn G p)) (e1' l))), ⟨κq, fun p r Z => ?_, fun v w e r Z hZ a b => ?_⟩, fun y => rfl, fun l r y z => ?_⟩
  · have h : aa p r Z ∈ RQ := by
      have rq : ∀ o r i, Tb o r i ∈ RQ := fun o r i => by obtain ⟨x, hx⟩ := (hTq o r i).2; rw [hx]; exact rq_rat x
      show dite _ _ _ ∈ RQ
      split_ifs
      · exact sum_mem fun i _ => by split_ifs; exacts [rq _ _ _, zero_mem _]
      · exact zero_mem _
    obtain ⟨x, hx⟩ := h; exact ⟨x, hx.symm⟩
  · obtain ⟨l, hl⟩ := h2 v w e
    have key : ∀ p, p = R (orbO G l) → ∀ r : Idx n (turn G p), p.1 ∈ Z → p.2 ∈ Z → 0 < aa p r Z := by
      rintro _ rfl r a b
      obtain ⟨i, hi⟩ := (t1 _ ⟨Z, hZ⟩).1 ⟨a, b⟩
      rw [aR, Finset.sum_eq_single i, ite_eq_left (congrArg Subtype.val hi)]
      · exact (hTq _ _ _).1
      · intro j _ hj; exact ite_eq_right fun k => hj (t2 _ (Subtype.ext (k.trans (congrArg Subtype.val hi).symm)))
      · exact fun k => absurd (Finset.mem_univ i) k
    exact key _ (by rw [hl]; exact rep1 l) r a b
  have gm : D.mv s(e0 l, e1 l) = gl l := mv1 l
  unfold CutData.Ec
  rw [LinearMap.comp_apply, gm]
  obtain ⟨y', rfl⟩ : ∃ y', gl l • y' = y := ⟨(gl l)⁻¹ • y, smul_inv_smul _ _⟩
  obtain ⟨z', rfl⟩ : ∃ z', ac (ρ (gl l)).1 z' = z := ⟨ac (ρ (gl l)⁻¹).1 z, by rw [ac_mul, mul_inv_cancel, ac_one]⟩
  rw [inv_smul_smul, ac_mul, inv_mul_cancel, ac_one, ep_smul hn]
  show D.Eo (D.rep s(e0 l, e1 l)) (cast _ (E (orbO G l) r)) y' z' = _
  rw [Eo_cast D (e1' l)]
  unfold CutData.Eo
  rw [Ct_apply]
  have z1 : (ac (ρ (gl l)).1 z').1 = z'.1 := rfl
  rw [z1]
  have hf : ∀ i, HF (X (gl l • y')) (tri l i).1 (ac (ρ (gl l)).1 z') = HF (X y') (tri (orbO G l).out i).1 z' := fun i => by
    have := t3 (gl l) (orbO G l).out i
    rw [hg] at this
    rw [this]; exact HF_smul C _ _ _ _
  have ht : ta (X y' (R (orbO G l)).1) (X y' (R (orbO G l)).2) z' = σ l * ta (X (gl l • y') (e0 l)) (X (gl l • y') (e1 l)) (ac (ρ (gl l)).1 z') := by
    show ta (X y' (e0 (orbO G l).out)) (X y' (e1 (orbO G l).out)) z' = _
    rcases hσ l with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [← a, ← b, C.equi, C.equi, ta_iso, c, one_mul]
    · rw [← a, ← b, C.equi, C.equi, ta_iso, c, ta_swap (X y' (e0 (orbO G l).out)), neg_one_mul, neg_neg]
  rw [ht]
  simp only [hf]
  congr 1
  · have : ∀ Z : Set V, (if Z ∈ {Z | Fc X Z ∧ (R (orbO G l)).1 ∈ Z ∧ (R (orbO G l)).2 ∈ Z} then D.a (R (orbO G l)) (E (orbO G l) r) Z * HF (X y') Z z' else 0) =
        ∑ i, if (tri (orbO G l).out i).1 = Z then Tb (orbO G l) r i * HF (X y') Z z' else 0 := fun Z => by
      show (if _ then aa _ _ _ * _ else 0) = _
      rw [aR, Equiv.symm_apply_apply]
      split_ifs with q
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      · refine (Finset.sum_eq_zero fun i _ => ite_eq_right fun k => q ?_).symm
        have := (t1 (orbO G l).out (tri (orbO G l).out i)).2 ⟨i, rfl⟩
        rw [← k]; exact ⟨(tri (orbO G l).out i).2, this⟩
    refine (Finset.sum_congr rfl fun Z _ => (by convert this Z : _ = ∑ i, if (tri (orbO G l).out i).1 = Z then Tb (orbO G l) r i * HF (X y') Z z' else 0)).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · show _ * (z'.1 + κ * _ * _) = _
    ring


end

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
attribute [local instance] DatX.fQ DatX.fP DatX.fI DatX.fW

open PL.N2.St in
set_option maxHeartbeats 1600000 in
/-- The choices of Lemma 3.4 exist for each `G`-carrier. The stars at the vertices are stars, and which new vertex lies on which form does not depend on `y`. The numbers of the cuts are rational, and the coefficients of all facet forms, cuts and forms `h_v` are regular in `y`. -/
theorem datX_full (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) : ∃ T : DatX ρ X V0, (∀ y v, PT4.Dm.Star (T.B y v) fun i => T.A y (T.r v i)) ∧
      (∃ Z : T.P → (Σ v, T.W v) → Prop, ∀ y p q, T.A y p ⬝ᵥ T.xx y q.1 q.2 = 0 ↔ Z p q) ∧
      RationalCuts T.D ∧ (∀ p a, Reg E0 H0 fun y => T.A y p a) ∧ ∀ v a, Reg E0 H0 fun y => T.B y v a := by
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
  obtain ⟨Tb, κ, c, k, ⟨hTq, hT, -⟩, ⟨κ0, κ1⟩, ⟨c0, -⟩, cc⟩ := star μ (fun o => {p : (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o) // p.1 ≠ .inl 0 ∧ p.2 ≠ .inl 0}) th w (fun _ p => p.1)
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
  obtain ⟨D, γ, hrat, hep, hEc⟩ := cut_rational C hn h1 h2 h3 h4 (tri := Cc.tri) (fun l F => n4 l F) t2 (fun g l i => congrArg Subtype.val (n5 g l i)) E hE gl hg σ hσ Tb (fun o p q i a b => hT o ⟨(p, q), a, b⟩ i) hTq κ ⟨κ, rfl⟩ (by exact_mod_cast κ0) (by exact_mod_cast κ1) c k c0
  have hε : (fun y : Basic E0 H0 => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ k)⁻¹) = fun y => D.ep y := funext fun y => (hep y).symm
  have epr : Reg E0 H0 fun y => D.ep y := hε ▸ PL.N2.St.eps_reg c k c0
  have htr : ∀ F a, Reg E0 H0 fun y => ht X y F a := (top_car C φi φr y0).lr
  have s0r : ∀ a, Reg E0 H0 fun _ => (Pi.single 0 1 : EV (m + 2)) a := fun a => reg_single 0 a
  have wr : ∀ l r, Reg E0 H0 fun y => w y l r := fun l r => by
    rcases σ1 l with q | q
    · show Reg E0 H0 fun y => σ l * _
      rw [q]; simpa only [one_mul] using reg_g ga (gl l)⁻¹ (slo_reg ga _ (E (orbO G l) r))
    · show Reg E0 H0 fun y => σ l * _
      rw [q]; simpa only [neg_one_mul] using (reg_g ga (gl l)⁻¹ (slo_reg ga _ (E (orbO G l) r))).neg
  have thr : ∀ l a, Reg E0 H0 fun y => th y l a := fun l a =>
    ve_reg (φ := fun y => ta (X y (e0 l)) (X y (e1 l))) (fun z hz => ta_reg C.reg (Xne l) (hz 0) fun k => hz k.succ) a
  rw [hε] at cc
  obtain ⟨⟨W, fW, xx, inc, hK⟩, hSt, srv⟩ := cc
  have s0 : ∀ z : EV (m + 2), (Pi.single 0 1 : EV (m + 2)) ⬝ᵥ z = z 0 := fun z => by rw [single_dotProduct, one_mul]
  let ν : Fa X ⊕ (Σ l : L, Fin 3 ⊕ μ (orbO G l)) → FN D := fun p => match p with | .inl F => .inl F.1 | .inr ⟨l, r⟩ => .inr ⟨s(e0 l, e1 l), γ l r⟩
  refine ⟨⟨Q, φ, φi, φr, φg, Fa X ⊕ (Σ l : L, Fin 3 ⊕ μ (orbO G l)), fun v => Fin (m + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (Cc.ed v a))), rrD (ν := fun l => μ (orbO G l)) Cc, fun v => ?_, D, ν, ?_, fun F => ⟨.inl F, rfl⟩, fun p => ?_,
    fun y => cutS Cc Tb (ht X) (Pi.single 0 1) th w κ (fun y => D.ep y) y, fun p y z => ?_, fun v p' => ?_, fun y => capJ Cc (ht X y) (Pi.single 0 1) (D.ep y), fun v y z => ?_, W, xx, fun y => (hK y).1, fun y p b h => ?_,
    fun y v b h => ((hK y).2 (.inr v) (.inl b)).1 h, fun y v a => ((hK y).2 (.inr v) (.inr ⟨v, a⟩)).2 rfl, fun y v z z0 h1 h2 => ?_, fun v => ?_⟩, ?_, ?_, hrat, fun p a => ?_, fun v a => ?_⟩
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
  · rcases p with F | ⟨l, r⟩
    · exact htr F a
    · show Reg E0 H0 fun y => (∑ i, Tb (orbO G l) r i • ht X y (Cc.tri l i) - D.ep y • ((Pi.single 0 1 : EV (m + 2)) + (κ * w y l r) • th y l)) a
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      refine (Reg.sum _ fun i => ?_).sub (epr.mul ((s0r a).add (((Reg.const κ).mul (wr l r)).mul (thr l a))))
      obtain ⟨x, hx⟩ := (hTq (orbO G l) r i).2
      rw [hx]; exact (Reg.const x).mul (htr _ a)
  · show Reg E0 H0 fun y => (∑ i, ht X y (Cc.Hv v i) - (40 * D.ep y) • (Pi.single 0 1 : EV (m + 2))) a
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Reg.sum _ fun i => htr _ a).sub (Reg.mul (Reg.mul ?_ epr) (s0r a))
    exact reg_rq (by exact_mod_cast rq_rat 40)


end

/-! ## 2. Lemma 3.4 for one choice of the cuts -/

section
open NamelessShapes.Remarks (KK UU)
open NamelessShapes.CarrierStars
open MarkedFacets.LargeLayouts
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
attribute [local instance] DatX.fQ DatX.fP DatX.fI DatX.fW

/-- The coefficients of the form `φ y` are regular functions of `y`: the coefficient of the first coordinate of `ℝ × ℝ^d` and those of the coordinates `x_k` of `ℝ^d`. -/
def RegularCoefficients (φ : Basic E0 H0 → Dual ℝ (Eh (m + 1))) : Prop :=
  Reg E0 H0 (fun y => φ y (1, 0)) ∧ ∀ k, Reg E0 H0 fun y => φ y (0, Pi.single k 1)

theorem regular_of_vec {φ : Basic E0 H0 → Dual ℝ (Eh (m + 1))} {A : Basic E0 H0 → EV (m + 2)} (h : ∀ y z, φ y z = A y ⬝ᵥ chM (m + 1) z) (r : ∀ a, Reg E0 H0 fun y => A y a) : RegularCoefficients φ := by
  have e0 : chM (m + 1) ((1, 0) : Eh (m + 1)) = Pi.single 0 1 := by
    funext i; refine Fin.cases rfl (fun i => ?_) i
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]; rfl
  have e1 : ∀ k, chM (m + 1) ((0, Pi.single k 1) : Eh (m + 1)) = Pi.single k.succ 1 := fun k => by
    funext i; refine Fin.cases ?_ (fun i => ?_) i
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm]; rfl
    · show (Pi.single k 1 : Fin (m + 1) → ℝ) i = _
      simp only [Pi.single_apply, Fin.succ_inj]
  refine ⟨?_, fun k => ?_⟩
  · simp only [h, e0, dotProduct_single, mul_one]; exact r 0
  · simp only [h, e1, dotProduct_single, mul_one]; exact r k.succ


/-- **Lemma 3.4** for a `G`-carrier, with the numbers that the paper chooses: the vectors `a^r_l` and `κ` are rational, and the families `σ_v` have regular coefficients. -/
theorem lemma_3_4_rational (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) :
    ∃ (D : CutData G X V0) (ω : ℕ), RationalCuts D ∧ (∀ v ∈ V0, RegularCoefficients (hv D ω v) ∧ ∀ p ∈ IN D v, RegularCoefficients (fm ρ D p)) ∧ ClaimsAB ρ D ω := by
  obtain ⟨T, St, hZ, rat, rA, rB⟩ := datX_full hm3 cl hne C nf hn ga
  refine ⟨T.D, 40, rat, fun v hv0 => ?_, claimsAB_of hm3 hne C T St hZ⟩
  obtain ⟨u, rfl⟩ := (T.φr v).1 hv0
  refine ⟨regular_of_vec (T.hB u) (rB u), fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := (T.hI u p).1 hp
  exact regular_of_vec (T.hA _) (rA _)
end

/-! ## 3. The same cuts serve Lemma 3.4 and Section 4.2 -/

section
open PL.N2.Ex PT4.Fdm.W.Big
open NamelessShapes.CarrierStars NamelessShapes.LargeLayoutHosts
open MarkedFacets.LargeLayouts
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
attribute [local instance] DatX.fQ DatX.fP DatX.fI DatX.fW


/-- **One choice for Lemma 3.4 and for Section 4.2.** There are cuts `D` and an integer `ω` such that `κ` and the vectors `a^r_l` are rational, the families `σ_v` have regular coefficients, the claims (a) and (b) of Lemma 3.4 hold, and the
first paragraph of Section 4.2 holds for the same cuts. -/
theorem one_choice (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ (D : CutData G X V0) (ω : ℕ), RationalCuts D ∧ (∀ v ∈ V0, RegularCoefficients (hv D ω v) ∧ ∀ p ∈ IN D v, RegularCoefficients (fm ρ D p)) ∧ ClaimsAB ρ D ω ∧ LargeHosts C D ω := by
  obtain ⟨T, St, hZ, rat, rA, rB⟩ := datX_full (by omega) cl hne C nf hn ga
  refine ⟨T.D, 40, rat, fun v hv0 => ?_, claimsAB_of (by omega) hne C T St hZ, largeHosts_of C nf hn ga ρr T ⟨_, hne.some_mem⟩⟩
  obtain ⟨u, rfl⟩ := (T.φr v).1 hv0
  refine ⟨regular_of_vec (T.hB u) (rB u), fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := (T.hI u p).1 hp
  exact regular_of_vec (T.hA _) (rA _)
end

end NamelessShapes.SameCuts
end

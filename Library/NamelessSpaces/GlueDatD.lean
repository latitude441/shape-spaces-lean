/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueDatC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the choice of the cuts for a carrier, before (3.7), with Lemma 3.4. Written from the Lean proof.

ta_reg. The form tau is a quotient of polynomials in the coordinates of the two ends of the edge, with the denominator |w - v|^2, which is not 0. So its values at rational vectors are regular.
dat_ex. The names, the action and the open family of the carrier satisfy the hypotheses of the star lemma. For each orbit of edges take the names of the slopes with the slope 0 first. The star lemma gives the vectors a^r_l, kappa and eps, and the polytope K_y, the facets P_v, the regions U_v and the hosts for each N. The conditions on the differences give (3.5). cut_ex says that the forms are the cuts of the paper. The reflections in G fix no point of S, so on a mirror edge some slope is not 0, and the set of the slopes is not empty.

=== STATEMENTS
* dat_ex : Let d >= 4, let S be a closed non-empty basic set on which G acts by regular maps that keep the norm, and let a carrier over S be given such that no reflection in G fixes a point of S. Then there are all choices for the polytopes P_y: names of V_0 as G x Q, cuts as in the paper, one polytope K_y for each y with one table, the regions U_v, and hosts for the family of stars at each v in V_0 with at least N vertices, for each N.
* ta_reg : For two vertices with regular coordinates that are different for all y, the value of the form tau at a rational vector is a regular function of y.
-/

/-! # Nameless spaces: glue dat d

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PT4.Dm (EV Pol)

open PT4.Jc (CombJ Edg capJ)

open PT4.Fp (Reg)

open PT4.Gf (av)

open PT4.Syd (FServedG)

open PT4.Syd (sh)

open PL.N2.St

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet)

open PT4.Mf (chM hm)

open scoped Classical

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

/-- ALL CHOICES: the names `V₀ = G × Q`; the names `P` of the facet forms and of the cuts, and those (`I v`) of the forms at a corner; the cuts `D` of the paper; their vectors `A y p`, `B y v` in `R^(d+1)`;
the polytope `K_y` with the vertices outside `V₀` and the vertices of the `P_v`; the region `U_v`; the hosts, for each number `N` after all other choices -/
structure Dat (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (X : Basic E0 H0 → V → Fin (m + 1) → ℝ) (V0 : Set V) where
  Q : Type
  [fQ : Fintype Q]
  φ : G × Q → V
  φi : Function.Injective φ
  φr : ∀ v, v ∈ V0 ↔ ∃ p, φ p = v
  φg : ∀ g p, φ (sh g p) = g • φ p
  P : Type
  [fP : Fintype P]
  I : G × Q → Type
  [fI : ∀ v, Fintype (I v)]
  r : ∀ v, I v → P
  ri : ∀ v, Function.Injective (r v)
  D : CutData G X V0
  ν : P → FN D
  νi : Function.Injective ν
  νF : ∀ F : Fa X, ∃ p, ν p = .inl F.1
  νc : ∀ p, (∃ v, ν p ∈ IN D (φ v)) ∨ ∃ F : Fa X, ν p = .inl F.1
  A : Basic E0 H0 → P → EV (m + 2)
  hA : ∀ p y z, fm ρ D (ν p) y z = A y p ⬝ᵥ chM (m + 1) z
  hI : ∀ v p', p' ∈ IN D (φ v) ↔ ∃ i, ν (r v i) = p'
  B : Basic E0 H0 → G × Q → EV (m + 2)
  hB : ∀ v y z, hv D 40 (φ v) y z = B y v ⬝ᵥ chM (m + 1) z
  W : G × Q → Type
  [fW : ∀ v, Fintype (W v)]
  xx : Basic E0 H0 → ∀ v, W v → EV (m + 2)
  polK : ∀ y, Pol (xK (fun b => hm (X y) b.1) (xx y) : Au V0 ⊕ (Σ v, W v) → EV (m + 2)) (Sum.elim (A y) (B y))
  tA : ∀ y p (b : Au V0), A y p ⬝ᵥ hm (X y) b.1 = 0 → ∃ F : Fa X, ν p = .inl F.1
  tB1 : ∀ y v (b : Au V0), B y v ⬝ᵥ hm (X y) b.1 ≠ 0
  tB2 : ∀ y v a, B y v ⬝ᵥ xx y v a = 0
  hU : ∀ y v z, z ≠ 0 → B y v ⬝ᵥ z ≤ 0 → (∀ i, 0 ≤ A y (r v i) ⬝ᵥ z) → 0 < z 0 ∧ (∀ p, (∀ i, r v i ≠ p) → 0 < A y p ⬝ᵥ z) ∧ ∀ v', v' ≠ v → 0 < B y v' ⬝ᵥ z
  srv : ∀ v N, FServedG True 0 0 E0 H0 N (fun y => B y v) fun y i => A y (r v i)

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

theorem ta_reg (hX : ∀ a k, Reg E0 H0 fun y => X y a k) {v w : V} (h : ∀ y, X y v ≠ X y w) {z : Eh (m + 1)} (z1 : ∃ q : ℚ, z.1 = q) (z2 : ∀ k, ∃ q : ℚ, z.2 k = q) : Reg E0 H0 fun y => ta (X y v) (X y w) z := by
  have q : ∀ c : ℚ, Reg E0 H0 fun _ => (c : ℝ) := Reg.const
  have qz : Reg E0 H0 fun _ => z.1 := by obtain ⟨c, hc⟩ := z1; rw [hc]; exact q c
  have qk : ∀ k, Reg E0 H0 fun _ => z.2 k := fun k => by obtain ⟨c, hc⟩ := z2 k; rw [hc]; exact q c
  have d : ∀ k, Reg E0 H0 fun y => (X y w - X y v) k := fun k => (hX w k).sub (hX v k)
  have n0 : ∀ y, (X y w - X y v) ⬝ᵥ (X y w - X y v) ≠ 0 := fun y k => h y (sub_eq_zero.1 (dotProduct_self_eq_zero.1 k)).symm
  show Reg E0 H0 fun y => 2 / ((X y w - X y v) ⬝ᵥ (X y w - X y v)) * ((X y w - X y v) ⬝ᵥ z.2 - ((X y w - X y v) ⬝ᵥ ((1 / 2 : ℝ) • (X y v + X y w))) * z.1)
  have h2 : Reg E0 H0 fun _ => (2 : ℝ) := by simpa using q 2
  have h3 : Reg E0 H0 fun _ => (1 / 2 : ℝ) := by have := q (1 / 2); convert this using 2; push_cast; ring
  exact (h2.div (Reg.sum _ fun k => (d k).mul (d k)) n0).mul ((Reg.sum _ fun k => (d k).mul (qk k)).sub ((Reg.sum _ fun k => (d k).mul (h3.mul ((hX v k).add (hX w k)))).mul qz))

set_option maxHeartbeats 1600000 in
theorem dat_ex (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) : Nonempty (Dat ρ X V0) := by
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  obtain ⟨Q, fQ, φ, φi, φr, φg⟩ := names_ex C
  let _ := actA C
  let _ := actF C
  have TF := top_car C φi φr y0
  obtain ⟨L, iL, aL, J, iJ, Cc, ⟨n1, n2, n3, n4, n5, n6⟩, star⟩ := lem_star hm3 cl hne TF (fun _ _ => rfl) (gc_car C φi φr φg y0)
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
    fun y v b h => ((hK y).2 (.inr v) (.inl b)).1 h, fun y v a => ((hK y).2 (.inr v) (.inr ⟨v, a⟩)).2 rfl, fun y v z z0 h1 h2 => ?_, fun v N => ?_⟩⟩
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
  · have := srv v N 0 0; exact this

end

end PL.N2.Gl

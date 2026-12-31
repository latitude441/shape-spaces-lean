/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Geometry
public import Library.GroupWithMarkedFaces.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Theorem D. Written from the Lean proof.

asmB. (1) Take the numbers of the cuts, the hosts and the data of the glueing. The first coordinate of each vertex vector is positive, so the lists are lists of points of R^d. The glueing theorem gives polytopes with one list of faces, and each realization is projectively equivalent to the polytope for exactly one point of S. (2) The group G acts on the names by h(b) = hb and h((g,q),u) = ((hg,q),u). By the equivariance of the first polytope and of the hosts this action goes with the isometries. It is faithful, because it is free on the corners. (3) Continuity: the graph of the corners is connected and has two orbits, so some edge joins two orbits (free_edge). At this edge the slopes give back the coordinates of the point of S at one end. These numbers depend continuously on the realization (state_Q'). (4) Let b be a symmetry of the face lattice. The list with the names changed by b is a realization, so it is equivalent to the polytope of some point y'. The hosts of one orbit are rigid against all other vertices. This gives a in G such that y' is the image of y under the inverse of a and such that the linear map is a multiple of the isometry of a on the vertices. Two vertices on one ray are equal, so b is the action of a. (5) For a face of marked vertices add the forms of the first polytope that are 0 on it. The sum is >= 0 at all vertices, it is 0 at the marked vertices of the face only, and it is positive on each host, because one of these forms is not at that corner.

=== STATEMENTS
* asmB : Let a family of polytopes over a basic set S with an action of G by regular maps be given, with corners G x Q and marked vertices, which moves with the points of S. Then, for each N, there is a family of polytopes over S with more than N vertices, one list of faces, regular coordinates and a faithful action of G on the names that goes with the isometries; each realization is projectively equivalent to the polytope of exactly one point of S, and this point depends continuously on the realization; each symmetry of the face lattice comes from G; the marked vertices keep their places; and a face of the first polytope that contains no corner is a face of the new polytope.
* free_edge : In a connected graph on G x Q, where Q has at least two elements, some edge joins two different orbits.
-/

/-! # Group with marked faces: assembly

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp PT4Fin

open PT4.Du (Eqv Cht)

open PT4.Fdm (TabR state_P homeo_end)

open PT4.Jc.Ns (GoodTablesN)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv qr)

/-- `state_P` for states q y with names y, where all data move with the state -/
theorem state_Q' {D : ℕ} {ι φ μ : Type} [Fintype ι] [Fintype φ] [Fintype μ] {K : Type} {q : K → μ → ℝ} (qi : Function.Injective q) {X : Type} {Pr : (X → ℝ) → Prop} (hP : PT4.Topo.Alg Pr) {x : K → ι → EV (D + 2)} {h : K → φ → EV (D + 2)} (P : ∀ j, Pol (x j) (h j))
    (tab : ∀ j j' F i, h j F ⬝ᵥ x j i = 0 ↔ h j' F ⬝ᵥ x j' i = 0)
    {W : X → ι → EV (D + 2)} (Wc : ∀ i a, Pr fun z => W z i a) {st : X → K} {g : X → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {k : X → ι → ℝ} (hW : ∀ z i, 0 < k z i ∧ W z i = k z i • g z (x (st z) i))
    (F : Fin D → φ) (R : Fin 3 ⊕ μ → φ) {α : Fin 3 ⊕ μ → Fin D → ℝ} {e c : K → ℝ} {S t : K → EV (D + 2)} (e0 : ∀ y, 0 < e y) (c0 : ∀ y, 0 < c y)
    (hR : ∀ y r, h y (R r) = PT4.Fdm.EcR α (e y) (c y) (q y) (fun i => h y (F i)) (S y) (t y) r)
    (tk : ∀ y z, (∀ i, h y (F i) ⬝ᵥ z = 0) → S y ⬝ᵥ z = 0 → t y ⬝ᵥ z = 0 → z = 0) (m : μ) : Pr fun z => q (st z) m := by
  let K' : Set (μ → ℝ) := Set.range q
  choose b hb using fun k : K' => k.2
  have hb' : ∀ y, b ⟨q y, y, rfl⟩ = y := fun y => qi (hb _)
  exact state_P (K := K') hP (x := fun k => x (b k)) (h := fun k => h (b k)) (fun k => P _) (fun k k' => tab _ _) Wc (st := fun z => ⟨q (st z), st z, rfl⟩) (g := g) (k := k)
    (fun z i => by simp only [hb']; exact hW z i) F R (α := α) (e := fun k => e (b k)) (c := fun k => c (b k)) (S := fun k => S (b k)) (t := fun k => t (b k)) (fun _ => e0 _) (fun _ => c0 _)
    (fun k r => by rw [hR, hb]) (fun k z => tk _ z) m

variable {D : ℕ} {G Q N L B ν st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [Fintype ν] [Fintype st] [MulAction G N] [MulAction G L] [MulAction G B]
  {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2} (S : GNam C)
  {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)] (ne : (Basic E0 H0).Nonempty) (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
  {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {H : Basic E0 H0 → N → EV (D + 2)} {u : Basic E0 H0 → G × Q → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)} (E : GEq T H (Pi.single 0 1) u f)
  (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z))
  (R : ∀ y, RlzJ C (H y) (Pi.single 0 1) (u y) (f y)) {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j) (zi : Function.Injective ze)
  (zc : ∀ (Z : Type) [TopologicalSpace Z] (f : Z → Basic E0 H0), (∀ j, Continuous fun z => ze (f z) j) → Continuous f)
  (nf : ∀ (g : G) l, sh g (C.e0 l) = C.e1 l → ∀ y : Basic E0 H0, g • y ≠ y)

omit [Fintype L] [Fintype N] [Fintype B] [MulAction G N] [MulAction G L] [MulAction G B] in
/-- an edge between two orbits -/
theorem free_edge (C : CombJ D (G × Q) N L B fun v => J v.2) [Nontrivial Q] : ∃ l, (C.e0 l).2 ≠ (C.e1 l).2 := by
  by_contra hc
  push Not at hc
  obtain ⟨q, q', hq⟩ := exists_pair_ne Q
  refine hq ?_
  have : ∀ w, Relation.ReflTransGen (adjJ C) ((1 : G), q) w → w.2 = q := fun w h => by
    induction h with
    | refl => rfl
    | tail _ e ih => obtain ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e; exacts [(hc l).symm.trans ih, (hc l).trans ih]
  exact (this ((1 : G), q') (C.con _ _)).symm

include S E R ne ar Hr ur fr Tr hT zr zi zc nf in
set_option maxHeartbeats 1000000 in
/-- THE POLYTOPES over a base that moves with the state: the theorem `asmG` with marked vertices b in B -/
theorem asmB [Nontrivial Q] (hD : 2 ≤ D) (GT : GoodTablesN D) (N0 : ℕ) : ∃ (V : Type) (_ : Fintype V) (w : Basic E0 H0 → V → Fin (D + 1) → ℝ) (pm : G →* Equiv.Perm V) (e : B → V),
    N0 < Fintype.card V ∧ Function.Injective pm ∧ (∀ y, PU6.IsPolytope (w y)) ∧ (∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl V)) ∧
    (∀ y (W : V → Fin (D + 1) → ℝ), PU6.IsCombIso (w y) W (Equiv.refl V) → ∃! y', PU6.IsProjIso (w y') W (Equiv.refl V)) ∧ (∀ V' k, Reg E0 H0 fun y => w y V' k) ∧
    (∀ g y V', T g (Fin.cons 1 (w y V')) = Fin.cons 1 (w (g • y) (pm g V'))) ∧
    (∀ (Z' : Type) [TopologicalSpace Z'] (W : Z' → V → Fin (D + 1) → ℝ) (f : Z' → Basic E0 H0), (∀ a k, Continuous fun z => W z a k) → (∀ z, PU6.IsProjIso (w (f z)) (W z) (Equiv.refl V)) → Continuous f) ∧
    (∀ y (β : Equiv.Perm V), PU6.IsCombIso (w y) (w y) β → ∃ g, β = pm g) ∧
    Function.Injective e ∧ (∀ g b, e (g • b) = pm g (e b)) ∧ (∀ y b, (Fin.cons 1 (w y (e b)) : EV (D + 2)) = f y b) ∧
    ∀ ρ : Set B, (∀ b, (∀ n, (∀ a ∈ ρ, C.Zn n a) → C.Zn n b) → b ∈ ρ) → (∀ v, ∃ n, (∀ a ∈ ρ, C.Zn n a) ∧ ∀ m, C.Hv v m ≠ n) → ∀ y, PU6.IsFace (w y) (e '' ρ) := by
  classical
  obtain ⟨l1, hl1⟩ := free_edge C
  have : Nonempty L := ⟨l1⟩
  have hs : ∀ g y, T g y 0 = y 0 := fun g y => by have := E.hs g y; rwa [s0_dot, s0_dot] at this
  obtain ⟨δ, e, c, Tb, P, base⟩ := hosts1 S ar Hr (reg_single 0) ur fr R zr hD GT ne
  obtain ⟨U, Sf, fU, fS, x, t, Z, hN, HH, LK, xe, xr, x0, f0, n, rc, hn, hx, hf⟩ := hostsA S E P hT ar Tr (N0 + 1) (Classical.arbitrary Q) base
  have nU : ∀ q, Nonempty (U q) := fun q => Fintype.card_pos_iff.1 (by have := hN q; omega)
  have : Nonempty (Basic E0 H0) := ne.to_subtype
  have GG := geoG S E R zi nf P xe (by omega)
  have p := PT4.Kg.glue_polK HH GG.toK
  have x0' : ∀ j V, 0 < XV f x j V 0 := fun j V => by
    rw [← s0_dot (XV f x j V)]
    refine (R j).s_pos (fun n => (p j).nn (.inl (.inl n)) V) ?_
    obtain ⟨m, hm⟩ := (p j).pos
    intro e; have := hm V; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  let w : Basic E0 H0 → (B ⊕ Σ v : G × Q, U v.2) → Fin (D + 1) → ℝ := fun j V k => XV f x j V k.succ / XV f x j V 0
  have hw : ∀ j V, chE (D + 1) (hom (w j) V) = (XV f x j V 0)⁻¹ • XV f x j V := fun j V => by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · show (1 : ℝ) = (XV f x j V 0)⁻¹ * XV f x j V 0; rw [inv_mul_cancel₀ (x0' j V).ne']
    · show XV f x j V k.succ / XV f x j V 0 = (XV f x j V 0)⁻¹ * XV f x j V k.succ; rw [div_eq_inv_mul]
  obtain ⟨c1, c2, c3, -⟩ := glue_endG HH GG LK (chE (D + 1)) w (fun j V => (XV f x j V 0)⁻¹) fun j V => ⟨inv_pos.2 (x0' j V), hw j V⟩
  have wr : ∀ V' k, Reg E0 H0 fun y => w y V' k := fun V k => by
    obtain ⟨κ, k0, hk⟩ : ∃ κ : Basic E0 H0 → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E0 H0 fun y => κ y * XV f x y V a := by
      rcases V with b | ⟨v, u⟩
      · exact ⟨fun _ => 1, fun _ => one_pos, fun a => by simp only [one_mul]; exact fr b a⟩
      · exact xr v u
    have : (fun y => w y V k) = fun y => (κ y * XV f x y V k.succ) / (κ y * XV f x y V 0) := funext fun y => (mul_div_mul_left _ _ (k0 y).ne').symm
    rw [this]
    exact (hk _).div (hk _) fun y => (mul_pos (k0 y) (x0' y V)).ne'
  let pm : G →* Equiv.Perm (B ⊕ Σ v : G × Q, U v.2) := MonoidHom.toHomPerm
    { toFun := fun g => Sum.map (g • ·) fun V => ⟨sh g V.1, V.2⟩
      map_one' := by
        funext V; rcases V with b | ⟨⟨a, q⟩, w⟩
        · show (Sum.inl ((1 : G) • b) : B ⊕ Σ v : G × Q, U v.2) = _; rw [one_smul]; rfl
        · show (Sum.inr ⟨(1 * a, q), w⟩ : B ⊕ Σ v : G × Q, U v.2) = _; rw [one_mul]; rfl
      map_mul' := fun g g' => by
        funext V; rcases V with b | ⟨⟨a, q⟩, w⟩
        · show (Sum.inl ((g * g') • b) : B ⊕ Σ v : G × Q, U v.2) = Sum.inl (g • g' • b); rw [mul_smul]
        · show (Sum.inr ⟨(g * g' * a, q), w⟩ : B ⊕ Σ v : G × Q, U v.2) = Sum.inr ⟨(g * (g' * a), q), w⟩; rw [mul_assoc] }
  have pmv : ∀ g (V : Σ v : G × Q, U v.2), pm g (.inr V) = .inr ⟨sh g V.1, V.2⟩ := fun g V => rfl
  have pmb : ∀ g (b : B), pm g (.inl b) = .inl (g • b) := fun g V => rfl
  have XE : ∀ g y V, XV f x (g • y) (pm g V) = T g (XV f x y V) := fun g y V => by
    rcases V with b | V
    · exact E.hf g y b
    · exact xe g V.1 y V.2
  let q0 : Q := Classical.arbitrary Q
  refine ⟨_, inferInstance, w, pm, .inl, ?_, fun g g' h => ?_, c1, c2, c3, wr, fun g y V => ?_, ?_, fun y β hβ => ?_, Sum.inl_injective, fun g b => rfl, fun y b => ?_, fun ρ hρ hρ' y => ?_⟩
  · have h1 : Fintype.card (U q0) ≤ Fintype.card (B ⊕ Σ v : G × Q, U v.2) := Fintype.card_le_of_injective (fun w : U q0 => (.inr ⟨((1 : G), q0), w⟩ : B ⊕ Σ v : G × Q, U v.2)) fun a b h => by simpa using h
    have := hN q0; omega
  · have h1 := congrArg (fun e : Equiv.Perm (B ⊕ Σ v : G × Q, U v.2) => (e (.inr ⟨((1 : G), q0), Classical.arbitrary _⟩)).elim (fun _ => 1) fun V => V.1.1) h
    simp only [pmv, sh, mul_one, Sum.elim_inr] at h1; exact h1
  · have e1 : ∀ y V, (Fin.cons 1 (w y V) : EV (D + 2)) = (XV f x y V 0)⁻¹ • XV f x y V := hw
    rw [e1, e1, map_smul, XE, hs]
  · -- the state is continuous
    intro Z' _ W st' Wc hW
    have br : ∀ z, Eqv (XV f x (st' z)) (fun V => chE (D + 1) (hom (W z) V)) := fun z =>
      (Cht.proj (⟨chE (D + 1), fun V => (XV f x (st' z) V 0)⁻¹, fun V => ⟨inv_pos.2 (x0' (st' z) V), hw (st' z) V⟩⟩ : Cht (XV f x (st' z)) (w (st' z)))
        (show Cht (fun V => chE (D + 1) (hom (W z) V)) (W z ∘ Equiv.refl _) from ⟨chE (D + 1), fun _ => 1, fun V => ⟨one_pos, (one_smul ℝ _).symm⟩⟩)).1 (hW z)
    choose gg kk hg using br
    obtain ⟨si, hsi⟩ : ∃ si, si = Syd.sg (C.e0 l1).2 (C.e1 l1).2 := ⟨_, rfl⟩
    have s2 : si * si = 1 := by
      have h0 : Syd.sg (C.e0 l1).2 (C.e1 l1).2 ≠ 0 := fun h => hl1 (sg_zero h)
      rw [hsi]; unfold Syd.sg at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
    -- the slopes at the free edge
    let R' : Fin 3 ⊕ (ν ⊕ ν) → Fin 3 ⊕ Mu ν
      | .inl k => ![.inl 0, .inr (.inl (none, 0)), .inr (.inl (none, 1))] k
      | .inr (.inl j) => .inr (.inl (some j, 1))
      | .inr (.inr j) => .inr (.inr (none, some j))
    let q : Basic E0 H0 → ν ⊕ ν → ℝ := fun y m => 2 * (si * slo ze y (C.e0 l1) (C.e1 l1) (R' (.inr m)))
    have q1 : ∀ y j, si * q y (.inl j) + q y (.inr j) = 2 * ze ((C.e0 l1).1⁻¹ • y) j := fun y j => by
      show si * (2 * (si * ((ze ((C.e0 l1).1⁻¹ • y) j - ze ((C.e1 l1).1⁻¹ • y) j) / 2))) + 2 * (si * (Syd.sg (C.e0 l1).2 (C.e1 l1).2 * ((ze ((C.e0 l1).1⁻¹ • y) j + ze ((C.e1 l1).1⁻¹ • y) j) / 2))) = _
      rw [← hsi]; linear_combination (2 * ze ((C.e0 l1).1⁻¹ • y) j) * s2
    have qe : ∀ y r, si * slo ze y (C.e0 l1) (C.e1 l1) (R' r) = 1 / 2 * qr (q y) r := fun y r => by
      rcases r with k | m
      · fin_cases k
        · show si * 0 = 1 / 2 * 0; ring
        · show si * (Syd.sg (C.e0 l1).2 (C.e1 l1).2 / 2) = 1 / 2 * 1; rw [← hsi]; linear_combination (1 / 2 : ℝ) * s2
        · show si * (Syd.sg (C.e0 l1).2 (C.e1 l1).2) = 1 / 2 * 2; rw [← hsi]; linear_combination s2
      · show _ = 1 / 2 * (2 * (si * slo ze y (C.e0 l1) (C.e1 l1) (R' (.inr m)))); ring
    have qi : Function.Injective q := fun y y' h => smul_left_cancel (C.e0 l1).1⁻¹ (zi (funext fun j => by have := q1 y j; rw [h, q1 y'] at this; linarith))
    have key := fun m => state_Q' qi (PT4.Topo.alg_cont Z') p (fun j j' F V => (PT4.Kg.HF_tabK HH GG.toK j F V).trans (PT4.Kg.HF_tabK HH GG.toK j' F V).symm) (W := fun z V => chE (D + 1) (hom (W z) V)) (fun V a => ?_) (st := st') (g := gg) (k := kk) hg
      (fun k => .inl (.inl (C.tri l1 k))) (fun r => .inl (.inr (l1, R' r))) (α := fun r => Tb l1 (R' r)) (e := e) (c := fun y => c y / 2) (S := fun _ => Pi.single 0 1) (t := fun y => si • tauF C (H y) (u y) l1) (fun y => (P.sm y).e0) (fun y => half_pos (P.c0 y))
      (fun y r => by
        show EcG (Tb l1) (e y) (fun r => c y * slo ze y (C.e0 l1) (C.e1 l1) r) (fun i => H y (C.tri l1 i)) (Pi.single 0 1) (tauF C (H y) (u y) l1) (R' r) = PT4.Fdm.EcR (fun r => Tb l1 (R' r)) (e y) (c y / 2) (q y) (fun i => H y (C.tri l1 i)) (Pi.single 0 1) (si • tauF C (H y) (u y) l1) r
        unfold EcG PT4.Fdm.EcR
        beta_reduce
        have k : c y * slo ze y (C.e0 l1) (C.e1 l1) (R' r) = c y / 2 * qr (q y) r * si := by have := qe y r; linear_combination (-(c y * slo ze y (C.e0 l1) (C.e1 l1) (R' r))) * s2 + (c y * si) * this
        rw [k, smul_smul])
      (fun y z h1 h2 h3 => tau_ker (R y) l1 h1 h2 (by
        rw [smul_dotProduct, smul_eq_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_left fun h => by rw [h] at s2; norm_num at s2)) m
    · have h1 : Continuous fun z => (C.e0 l1).1⁻¹ • st' z := zc Z' _ fun j => by
        have h2 : (fun z => ze ((C.e0 l1).1⁻¹ • st' z) j) = fun z => (si * q (st' z) (.inl j) + q (st' z) (.inr j)) / 2 := funext fun z => by rw [q1]; ring
        rw [h2]; exact (Continuous.add (continuous_const.mul (key (.inl j))) (key (.inr j))).div_const 2
      have h3 : Continuous fun y : Basic E0 H0 => (C.e0 l1).1 • y := continuous_induced_rng.2 (continuous_pi fun m => PT4.Fp.Reg.cont (ar (C.e0 l1).1 m))
      have h4 : st' = fun z => (C.e0 l1).1 • (C.e0 l1).1⁻¹ • st' z := funext fun z => (smul_inv_smul _ _).symm
      rw [h4]; exact h3.comp h1
    · show Continuous fun z => (Fin.cons 1 (W z V) : EV (D + 2)) a
      refine Fin.cases ?_ (fun k => ?_) a
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]; exact Wc V k
  · -- no other automorphism
    let W' : Type := B ⊕ {V : Σ v : G × Q, U v.2 // V.1.2 ≠ q0}
    let e' : (G × U q0) ⊕ W' ≃ B ⊕ Σ v : G × Q, U v.2 := Equiv.ofBijective (Sum.elim (fun p => .inr ⟨(p.1, q0), p.2⟩) (Sum.elim Sum.inl fun V => .inr V.1)) (by
      constructor
      · rintro (⟨a, w1⟩ | (b | ⟨V, hV⟩)) (⟨a', w2⟩ | (b' | ⟨V', hV'⟩)) h
        · have h' : (⟨(a, q0), w1⟩ : Σ v : G × Q, U v.2) = ⟨(a', q0), w2⟩ := Sum.inr.inj h
          obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
          obtain rfl : a = a' := congrArg Prod.fst h1
          rw [eq_of_heq h2]
        · exact absurd h Sum.inr_ne_inl
        · have h' : (⟨(a, q0), w1⟩ : Σ v : G × Q, U v.2) = V' := Sum.inr.inj h
          exact absurd (by rw [← h']) hV'
        · exact absurd h Sum.inl_ne_inr
        · have h' : b = b' := Sum.inl.inj h
          rw [h']
        · exact absurd h Sum.inl_ne_inr
        · have h' : V = (⟨(a', q0), w2⟩ : Σ v : G × Q, U v.2) := Sum.inr.inj h
          exact absurd (by rw [h']) hV
        · exact absurd h Sum.inr_ne_inl
        · have h' : V = V' := Sum.inr.inj h
          exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext h'))
      · rintro (b | ⟨⟨a, q⟩, w1⟩)
        · exact ⟨.inr (.inl b), rfl⟩
        · by_cases h : q = q0
          · subst h; exact ⟨.inl (a, w1), rfl⟩
          · exact ⟨.inr (.inr ⟨⟨(a, q), w1⟩, h⟩), rfl⟩)
    let M : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2) := T
    let z : Basic E0 H0 → W' → EV (D + 2) := fun y V => XV f x y (e' (.inr V))
    have ce : ∀ y v, Syd.cv x0 (fun a : G => a⁻¹ • y) M (z y) v = XV f x y (e' v) := fun y v => by
      rcases v with ⟨a, w1⟩ | V
      · exact (hx a y w1).symm
      · rfl
    have CF : ∀ y, Syd.Cf x0 f0 (fun a : G => a⁻¹ • y) M (z y) := fun y => by
      refine ⟨fun v => ?_, fun a σ v hv => ?_⟩
      · obtain ⟨φ, h1, h2⟩ := (PT4.G.face_iff _ _).1 (PT4Fin.face_vertex _ (c1 y).2 (e' v))
        have h3 : ∀ V, dv ((φ.comp (chE (D + 1)).symm.toLinearMap)) ⬝ᵥ XV f x y V = XV f x y V 0 * φ (1, w y V) := fun V => by
          have h4 : XV f x y V = XV f x y V 0 • chE (D + 1) (hom (w y) V) := by rw [hw, smul_smul, mul_inv_cancel₀ (x0' y V).ne', one_smul]
          rw [dv_dot]
          show φ ((chE (D + 1)).symm (XV f x y V)) = _
          conv_lhs => rw [h4]
          rw [map_smul, LinearEquiv.symm_apply_apply, map_smul]; rfl
        refine ⟨dv ((φ.comp (chE (D + 1)).symm.toLinearMap)), ?_, fun v' hv' => ?_⟩
        · rw [ce, h3]
          have h5 : e' v ∈ {i | φ (1, w y i) = 0} := by rw [← h2]; rfl
          rw [show φ (1, w y (e' v)) = 0 from h5, mul_zero]
        · rw [ce, h3]
          refine mul_pos (x0' y _) (lt_of_le_of_ne (h1 _) fun h => hv' (e'.injective ?_))
          have h5 : e' v' ∈ ({e' v} : Set _) := by rw [h2]; exact h.symm
          exact h5
      · obtain ⟨c, c0, hc⟩ := hf a y σ
        have h1 : 0 < t (a, q0) y σ ⬝ᵥ XV f x y (e' v) := by
          refine lt_of_le_of_ne ((p y).nn (.inr ⟨(a, q0), σ⟩) (e' v)) fun h => ?_
          have b := (PT4.Kg.HF_tabK HH GG.toK y (.inr ⟨(a, q0), σ⟩) (e' v)).1 h.symm
          rcases k : e' v with b' | q'
          · rw [k] at b; exact b.elim
          · rw [k] at b
            obtain ⟨w1, h2, -⟩ := b
            exact hv w1 (e'.injective (by rw [k, h2]; rfl))
        rw [hc] at h1
        rw [ce]; exact pos_of_mul_pos_right h1 c0.le
    have hβ' : PU6.IsCombIso (w y) (fun V => w y (β V)) (Equiv.refl _) := (comb_re _ _ _).1 hβ
    obtain ⟨y', hy', -⟩ := c3 y _ hβ'
    obtain ⟨Φ, l, hl⟩ := (Cht.proj (⟨chE (D + 1), fun V => (XV f x y' V 0)⁻¹, fun V => ⟨inv_pos.2 (x0' y' V), hw y' V⟩⟩ : Cht (XV f x y') (w y'))
      (⟨chE (D + 1), fun V => (XV f x y (β V) 0)⁻¹, fun V => ⟨inv_pos.2 (x0' y (β V)), hw y (β V)⟩⟩ : Cht (fun V => XV f x y (β V)) (fun V => w y (β V)))).1 hy'
    have lin : ∀ V, Φ (XV f x y' V) = (l V)⁻¹ • XV f x y (β V) := fun V => by
      have h : XV f x y (β V) = l V • Φ (XV f x y' V) := (hl V).2
      rw [h, smul_smul, inv_mul_cancel₀ (hl V).1.ne', one_smul]
    obtain ⟨a', h1, c, c0, hc⟩ := rc G W' le_rfl (by
        have h1 : Function.Injective fun V : {V : Σ v : G × Q, U v.2 // V.1.2 ≠ q0} => (⟨V.1.1, Fin.cast (hn _ V.2) (Fintype.equivFin _ V.1.2)⟩ : Σ v : G × Q, Fin (n v.2)) := by
          rintro ⟨⟨v, u1⟩, hv⟩ ⟨⟨v', u2⟩, hv'⟩ h
          obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.1 h
          obtain rfl : v = v' := h2
          have h4 := (Fintype.equivFin (U v.2)).injective (Fin.cast_injective _ (eq_of_heq h3))
          have h5 : u1 = u2 := h4
          subst h5; rfl
        have h2 := Fintype.card_le_of_injective _ h1
        have h3 : Fintype.card (Σ v : G × Q, Fin (n v.2)) = ∑ v : G × Q, n v.2 := by simp [Fintype.card_sigma]
        rw [h3] at h2
        show Fintype.card (B ⊕ _) ≤ _
        rw [Fintype.card_sum]; exact Nat.add_le_add_left h2 _) (fun a => a⁻¹ • y') (fun a => a⁻¹ • y) M M (z y') (z y) (CF y') (CF y) Φ ((e'.trans β).trans e'.symm) (fun v => (l (e' v))⁻¹)
      (fun v => ⟨inv_pos.2 (hl _).1, by rw [ce, ce, lin]; simp⟩) 1
    have h2 : y' = a'⁻¹ • y := by have h3 : (1 : G)⁻¹ • y' = a'⁻¹ • y := h1; rwa [inv_one, one_smul] at h3
    refine ⟨a', Equiv.ext fun V => ?_⟩
    have T1 : ∀ e, T 1 e = e := fun e => (T 1).injective (by rw [← hT, one_mul])
    have h3 : (l V)⁻¹ • XV f x y (β V) = c • XV f x y (pm a' V) := by
      have h4 : XV f x (a' • y') (pm a' V) = T a' (XV f x y' V) := XE a' y' V
      rw [h2, smul_inv_smul] at h4
      rw [← lin, h4]
      have h5 := hc (XV f x y' V)
      rw [show M 1 = T 1 from rfl, T1, h2] at h5
      rw [← h2] at h5 ⊢; exact h5
    refine (p y).iv (pm a' V) (β V) (l V * c) ?_
    rw [mul_smul, ← h3, smul_smul, mul_inv_cancel₀ (hl V).1.ne', one_smul]
  · -- the marked vertices
    have e1 : (Fin.cons 1 (w y (.inl b)) : EV (D + 2)) = (f y b 0)⁻¹ • f y b := hw y (.inl b)
    have e2 : f y b 0 = 1 := by rw [← s0_dot (f y b)]; exact (R y).fs b
    rw [e1, e2, inv_one, one_smul]
  · -- the marked faces
    let g : EV (D + 2) := ∑ n, if ∀ a ∈ ρ, C.Zn n a then H y n else 0
    have gv : ∀ z, g ⬝ᵥ z = ∑ n, if ∀ a ∈ ρ, C.Zn n a then H y n ⬝ᵥ z else 0 := fun z => by
      simp only [g, sum_dotProduct]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    have nn : ∀ V n, 0 ≤ H y n ⬝ᵥ XV f x y V := fun V n => (p y).nn (.inl (.inl n)) V
    have nn' : ∀ V, ∀ n ∈ Finset.univ, 0 ≤ (if ∀ a ∈ ρ, C.Zn n a then H y n ⬝ᵥ XV f x y V else 0) := fun V n _ => by split_ifs; exacts [nn V n, le_rfl]
    have CCy : Cht (XV f x y) (w y) := ⟨chE (D + 1), fun V => (XV f x y V 0)⁻¹, fun V => ⟨inv_pos.2 (x0' y V), hw y V⟩⟩
    refine (CCy.face _).2 ⟨g, fun V => by rw [gv]; exact Finset.sum_nonneg (nn' V), ?_⟩
    ext V
    show V ∈ Sum.inl '' ρ ↔ g ⬝ᵥ XV f x y V = 0
    rw [gv, Finset.sum_eq_zero_iff_of_nonneg (nn' V)]
    rcases V with b | ⟨v, u'⟩
    · constructor
      · rintro ⟨b', hb', e⟩ n -
        obtain rfl := Sum.inl.inj e
        split_ifs with q
        · exact ((R y).fn n b').2.2 (q b' hb')
        · rfl
      · intro h
        refine ⟨b, hρ b fun n hn => ?_, rfl⟩
        have := h n (Finset.mem_univ n)
        rw [ite_eq_left hn] at this
        exact ((R y).fn n b).2.1 this
    · refine iff_of_false (by rintro ⟨b', -, e⟩; exact Sum.inl_ne_inr e) fun h => ?_
      obtain ⟨n, hn, hv⟩ := hρ' v
      have := h n (Finset.mem_univ n)
      rw [ite_eq_left hn] at this
      have fr := x_far (PT4.Kg.hst1 HH y) (GG.one y) v () u'
      exact (fr.1 (.inl n) (by rintro (m | ⟨a', r⟩) q; exacts [hv m (Sum.inl.inj q), Sum.inr_ne_inl q])).ne' this

end PT4.Gf

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Assembly
public import Library.SymmetryExactAnyDim.Subgroup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written for the theorem on the fields of realization with a group. The proof is that of `asmB` (Library/GroupWithMarkedFaces/Assembly.lean) with one changed step.

A class of functions is a set Pr of real functions on a set Z that contains the rational constants and is closed under +, * and 1/f for f without a zero (`PT4.Topo.Alg`). The continuous functions on a space are such a class, and so are the functions that are regular over the rational numbers in given coordinates.
alg_ev. Induction on the polynomial. alg_comp. A regular function is one quotient of two polynomials whose denominator has no zero, so alg_ev and 1/f give the claim. alg_adjoin. The set of the numbers c whose constant function is in the class is a subfield that contains the generator.
zeB_alg. A coordinate y_i is the quotient of the bounded coordinates y_i/(1+y_i^2) and 1/(1+y_i^2), and the second has no zero.
asmB_class. Only step (3) of `asmB` changes. Let W(z) be realizations and f(z) the points of S to which they belong, and let the coordinates of W(z) be in the class Pr. At an edge that joins two orbits the slopes q_m(f(z)) are values of one expression in the coordinates of W(z) that uses only +, * and 1/f, so they are in Pr (`state_Q'`). The number si at this edge is 1 or -1. So the bounded coordinates of a^(-1) f(z), where a is the element of G at the end of the edge, are in Pr: they are (si q_j + q'_j)/2. By the hypothesis zp the coordinates of a^(-1) f(z) are in Pr. The element a acts by a regular map, so by alg_comp the coordinates of f(z) = a (a^(-1) f(z)) are in Pr.

=== STATEMENTS
* alg_ev : If the coordinates c_i(z) are in a class of functions, then each polynomial with rational coefficients in them is in the class.
* alg_comp : If h is regular on a basic set and the coordinates of f(z) are in a class of functions, then h(f(z)) is in the class.
* alg_adjoin : If the constant function kappa is in a class of functions, then so is each constant function with a value in Q(kappa).
* zeB_alg : If the bounded coordinates of f(z) are in a class of functions, then so are the coordinates of f(z).
* asmB_class : The statement of `asmB` with one clause changed. In place of "the point f(z) of S that belongs to the realization W(z) depends continuously on z if W(z) does" it says: for each class of functions on a set Z, if the coordinates of the realizations W(z) are in the class, then the coordinates of f(z) are in the class. With the continuous functions this is the clause of `asmB`. With the functions that are regular in the coordinates of the realization it says that the point of S is a regular function of the realization.
-/

/-! # Group with marked faces: the assembly for every class of functions -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp PT4Fin

open PT4.Du (Eqv Cht)

open PT4.Fdm (TabR state_P homeo_end)

open PT4.Jc.Ns (GoodTablesN)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv qr)

/-- A polynomial with rational coefficients in functions of a class is in the class. Hand proof: induction on the polynomial; the class has the rational constants and is closed under + and *. -/
theorem alg_ev {Z st : Type} {Pr : (Z → ℝ) → Prop} (hP : PT4.Topo.Alg Pr) {c : Z → st → ℝ} (h : ∀ i, Pr fun z => c z i) (p : MvPolynomial st ℚ) : Pr fun z => MvPolynomial.aeval (c z) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using hP.rat q
  | add p q h1 h2 => simp only [map_add]; exact hP.add h1 h2
  | mul_X p i h1 => simp only [map_mul, MvPolynomial.aeval_X]; exact hP.mul h1 (h i)

/-- A regular function h on a basic set, put after a map f whose coordinates are in a class, is in the class. Hand proof: h is one quotient of two polynomials and the denominator has no zero. -/
theorem alg_comp {Z st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)} {Pr : (Z → ℝ) → Prop} (hP : PT4.Topo.Alg Pr) {h : Basic E0 H0 → ℝ} (hr : Reg E0 H0 h) {f : Z → Basic E0 H0} (hf : ∀ i, Pr fun z => (f z).1 i) :
    Pr fun z => h (f z) := by
  obtain ⟨p, q, k⟩ := hr
  have e : (fun z => h (f z)) = fun z => MvPolynomial.aeval (f z).1 p / MvPolynomial.aeval (f z).1 q := funext fun z => (k (f z)).2
  rw [e]
  exact hP.div (alg_ev hP hf p) (alg_ev hP hf q) fun z => (k (f z)).1

/-- The constants of a class are a field: if the constant function κ is in the class, then so is each constant of Q(κ). Hand proof: induction on the element of Q(κ); for the inverse of 0 use 0. -/
theorem alg_adjoin {Z : Type} {Pr : (Z → ℝ) → Prop} (hP : PT4.Topo.Alg Pr) {κ : ℝ} (h : Pr fun _ => κ) {c : ℝ} (hc : c ∈ IntermediateField.adjoin ℚ {κ}) : Pr fun _ => c := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl : x = κ := hx; exact h
  | algebraMap q => exact hP.rat q
  | add a b _ _ h1 h2 => exact hP.add h1 h2
  | inv a _ h1 =>
    by_cases a0 : a = 0
    · rw [a0, _root_.inv_zero]; exact hP.zero
    · exact hP.inv (fun _ => a0) h1
  | mul a b _ _ h1 h2 => exact hP.mul h1 h2

/-- The coordinates of a point are in a class if its bounded coordinates are. Hand proof: y_i is the quotient of y_i/(1+y_i^2) and 1/(1+y_i^2). -/
theorem zeB_alg {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)} (Z : Type) (Pr : (Z → ℝ) → Prop) (hP : PT4.Topo.Alg Pr) (f : Z → Basic E0 H0) (h : ∀ j, Pr fun z => zeB (f z) j) (i : st) : Pr fun z => (f z).1 i := by
  have e : (fun z => (f z).1 i) = fun z => zeB (f z) (i, true) / zeB (f z) (i, false) := funext fun z => zeB_back _ _
  rw [e]
  exact hP.div (h _) (h _) fun z => (div_pos one_pos (den_pos _)).ne'

variable {D : ℕ} {G Q N L B ν st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [Fintype ν] [Fintype st] [MulAction G N] [MulAction G L] [MulAction G B]
  {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2} (S : GNam C)
  {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)] (ne : (Basic E0 H0).Nonempty) (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
  {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {H : Basic E0 H0 → N → EV (D + 2)} {u : Basic E0 H0 → G × Q → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)} (E : GEq T H (Pi.single 0 1) u f)
  (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z))
  (R : ∀ y, RlzJ C (H y) (Pi.single 0 1) (u y) (f y)) {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j) (zi : Function.Injective ze)
  (zp : ∀ (Z : Type) (Pr : (Z → ℝ) → Prop), PT4.Topo.Alg Pr → ∀ f : Z → Basic E0 H0, (∀ j, Pr fun z => ze (f z) j) → ∀ i, Pr fun z => (f z).1 i)
  (nf : ∀ (g : G) l, sh g (C.e0 l) = C.e1 l → ∀ y : Basic E0 H0, g • y ≠ y)

include S E R ne ar Hr ur fr Tr hT zr zi zp nf in
set_option maxHeartbeats 1000000 in
/-- THE POLYTOPES over a base that moves with the state, for every class of functions: the theorem `asmB` with the clause on continuity replaced by one for each class Pr of functions (closed under +, * and 1/f). It states: polytopes w(y), y in S, with more than N0 vertices, one list of faces, regular coordinates, a faithful action of G on the names that goes with the linear maps T; each realization belongs to exactly one y; if the coordinates of realizations W(z) are in a class Pr, then the coordinates of their points f(z) of S are in Pr; each automorphism comes from G; the marked vertices and the marked faces are kept. Hand proof: that of `asmB`; the changed step (3) is written at the top of the file. -/
theorem asmB_class [Nontrivial Q] (hD : 2 ≤ D) (GT : GoodTablesN D) (N0 : ℕ) : ∃ (V : Type) (_ : Fintype V) (w : Basic E0 H0 → V → Fin (D + 1) → ℝ) (pm : G →* Equiv.Perm V) (e : B → V),
    N0 < Fintype.card V ∧ Function.Injective pm ∧ (∀ y, PU6.IsPolytope (w y)) ∧ (∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl V)) ∧
    (∀ y (W : V → Fin (D + 1) → ℝ), PU6.IsCombIso (w y) W (Equiv.refl V) → ∃! y', PU6.IsProjIso (w y') W (Equiv.refl V)) ∧ (∀ V' k, Reg E0 H0 fun y => w y V' k) ∧
    (∀ g y V', T g (Fin.cons 1 (w y V')) = Fin.cons 1 (w (g • y) (pm g V'))) ∧
    (∀ (Z' : Type) (Pr : (Z' → ℝ) → Prop), PT4.Topo.Alg Pr → ∀ (W : Z' → V → Fin (D + 1) → ℝ) (f : Z' → Basic E0 H0), (∀ a k, Pr fun z => W z a k) → (∀ z, PU6.IsProjIso (w (f z)) (W z) (Equiv.refl V)) → ∀ i, Pr fun z => (f z).1 i) ∧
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
  · -- the state is in the class
    intro Z' Pr hP W st' Wc hW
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
    have key := fun m => state_Q' qi hP p (fun j j' F V => (PT4.Kg.HF_tabK HH GG.toK j F V).trans (PT4.Kg.HF_tabK HH GG.toK j' F V).symm) (W := fun z V => chE (D + 1) (hom (W z) V)) (fun V a => ?_) (st := st') (g := gg) (k := kk) hg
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
    · have sP : Pr fun _ => si := by
        rcases mul_self_eq_one_iff.1 s2 with h | h
        · rw [h]; exact hP.one
        · rw [h]; simpa using hP.rat (-1)
      have h1 : ∀ i, Pr fun z => ((C.e0 l1).1⁻¹ • st' z).1 i := zp Z' Pr hP _ fun j => by
        have h2 : (fun z => ze ((C.e0 l1).1⁻¹ • st' z) j) = fun z => (si * q (st' z) (.inl j) + q (st' z) (.inr j)) / 2 := funext fun z => by rw [q1]; ring
        rw [h2]; exact hP.div (hP.add (hP.mul sP (key (.inl j))) (key (.inr j))) (hP.nat 2) fun _ => two_ne_zero
      intro i
      have h4 : (fun z => (st' z).1 i) = fun z => ((C.e0 l1).1 • (C.e0 l1).1⁻¹ • st' z).1 i := funext fun z => by rw [smul_inv_smul]
      rw [h4]; exact alg_comp hP (ar (C.e0 l1).1 i) h1
    · show Pr fun z => (Fin.cons 1 (W z V) : EV (D + 2)) a
      refine Fin.cases ?_ (fun k => ?_) a
      · simp only [Fin.cons_zero]; exact hP.one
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

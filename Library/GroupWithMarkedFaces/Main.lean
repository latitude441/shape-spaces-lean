/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Core
public import Library.SymmetryExactAnyDim.Main
public import Library.SymmetryExactAnyDim.Witness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem D and Corollary 1.4.

group_faces. (1) A pyramid over F_j(y) has F_j(y) as a facet in each realization, so pyramids raise each dimension r_j to D = d - 1. The action on J is free, so each j is h i for exactly one h and one representative i of its orbit. The rule for F gives F_(hi)(y) = F_i(h^(-1) y). So it is enough to find lists e(g,i) with e(hg,i) = s(h) e(g,i) that have the shape F_i(g^(-1) y) over y; put e_(hi) = e(h,i). The set S is replaced by a homeomorphic basic set on which G acts by regular maps and on which the algebraic numbers of the construction are regular constants. (2) A family of polytopes with the marked facets F_i(y) is glued with a constant prism. The result has a simple vertex all of whose neighbours are simple and unmarked, and the graph of the simple unmarked vertices stays connected without it. (3) At each vertex g q_0 of a constant simple polytope with the group G this block, for the point g^(-1) y, is glued in a frame that moves with g. If g takes a vertex of the special graph to a neighbour, g is a reflection, and it fixes no point of S. (4) Cuts and hosts are put at the simple vertices as in the case without marks. At each edge the forms show the point y and the frame, or its image under the reflection of the edge. The second case would put two different vertices of one realization on one ray. So each realization has one point y, and the marked faces have the shapes that belong to y. The core of the argument for the dimension D + 1, D >= 3, is in another file.
exchange. Use group_faces for the group with the elements 1 and r, for S = J = the points 1 and -1 of the line with the sign action, and for the shapes F_u(y) = A if u y = 1 and B if u y = -1. The element r fixes no point of S and none of J. The coordinates of F_u(y) are polynomials in y of degree at most 1 with rational coefficients.

=== STATEMENTS
* group_faces : For each d >= 4 Theorem D holds, with W(y) in the class with the image y under Theta: for each finite group G of linear isometries of R^d that acts by basic maps on a non-empty basic set S such that no reflection in G fixes a point of S, each free action of G on a finite set J and each family of shapes F_j(y), regular in y, of polytopes of a dimension less than d with F_(hj)(hy) = F_j(y), and each N, there are a d-polytope with more than N vertices, an isomorphism s from G to the group of all its automorphisms, a homeomorphism from the space of its classes with names to S that commutes with G, continuous realizations W(y) such that g takes the vertex a of W(y) to the vertex s(g)(a) of W(gy), and pairwise disjoint lists e_j with e_(hj) = s(h) e_j that are marked faces of the shape F_j(y) in each realization whose class goes to y.
* exchange : Corollary 1.4: for d >= 4, a linear isometry r of R^d with r r = 1, r not 1, two realizations A and B with rational coordinates of a polytope of a dimension less than d, and each N there is a d-polytope with more than N vertices, with exactly the automorphisms 1 and s, s not 1, with exactly two classes with names, and with two disjoint lists e_1 and e_2 = s(e_1) that are marked faces of the shapes A, B in each realization of the first class and of the shapes B, A in each realization of the second class; and r takes the vertex a of a realization in the first class to the vertex s(a) of a realization in the second class, for all a.
-/

/-! # Group with marked faces

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.G

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.G (Real)

open PT4.Syd PT4.GConv

open PU6 (IsPolytope IsCombIso IsProjIso)

/-- THE STATEMENT in the dimension d: polytopes g_j of dimensions r_j < d, G acts freely on the finite set J of their names, g_(hj) = g_j and F_(hj)(hy) = F_j(y). The names of the vertices and the dimensions of g_(hj) and g_j are the same type and the same number; `cast` and `Fin.cast` are the identity along these equalities -/
def GroupFaces (d : ℕ) : Prop := ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d)), Function.Injective ρ → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], PT4.G.Basic S → S.Nonempty →
  (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → NoFix ρ S →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) → ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (g j)) →
  ∀ (F : ∀ j, S → Real (g j)), (∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) →
  ∀ (hI : ∀ (h : G) (j : J), I (h • j) = I j) (hr : ∀ (h : G) (j : J), r (h • j) = r j), (∀ h j i a, g (h • j) i a = g j (cast (hI h j) i) (Fin.cast (hr h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (hI h j) i) (Fin.cast (hr h j) a)) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* PT4.Grp.combAut v) (Θ : Cls v ≃ₜ S) (e : ∀ j, I j → V), N < Fintype.card V ∧ IsPolytope v ∧
      (∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) ∧ Geo ρ S v (fun g => (s g : Equiv.Perm V)) Θ ∧
      Apart e ∧ (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (hI h j) i))) ∧ ∀ (w : Real v) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)

theorem faceAs_cast {I I' V : Type} {r r' d : ℕ} (q : I' = I) (qr : r' = r) {f : I → Fin r → ℝ} {f' : I' → Fin r' → ℝ} (h : ∀ i a, f' i a = f (cast q i) (Fin.cast qr a)) {w : V → Fin d → ℝ} {e : I → V} (H : FaceAs f w e) :
    FaceAs f' w fun i => e (cast q i) := by
  subst q; subst qr
  have : f' = f := funext fun i => funext fun a => h i a
  rw [this]; exact H

set_option maxHeartbeats 1000000 in
/-- a free list: one representative of each orbit, all dimensions raised to d - 1 by pyramids -/
theorem group_faces {d : ℕ} (hd : 4 ≤ d) : GroupFaces d := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 + 1 := ⟨d - 4, by omega⟩
  intro G _ _ ρ ρi ν _ S _ hS Sne hG nfix J _ _ fr I _ r g hrd hg F hF hI hr hgg hFF N
  let J0 : Type := Quotient (MulAction.orbitRel G J)
  let mk : J → J0 := Quotient.mk (MulAction.orbitRel G J)
  have mk_s : ∀ (h : G) j, mk (h • j) = mk j := fun h j => Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, rfl⟩)
  have ex : ∀ j, ∃ h : G, h • (mk j).out = j := fun j => by
    have h1 : (MulAction.orbitRel G J) (mk j).out j := Quotient.exact (Quotient.out_eq (mk j))
    obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.1 h1
    exact ⟨h⁻¹, by rw [← hh]; exact inv_smul_smul h j⟩
  choose hh hhj using ex
  have frr : ∀ (a b : G) (j : J), a • j = b • j → a = b := fun a b j h => by
    have : b⁻¹ * a = 1 := fr _ j (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  have hhm : ∀ (h : G) j, hh (h • j) = h * hh j := fun h j => by
    refine frr _ _ (mk j).out ?_
    rw [mul_smul, hhj j]
    have := hhj (h • j); rwa [mk_s] at this
  have qI : ∀ j, I j = I (mk j).out := fun j => (congrArg I (hhj j)).symm.trans (hI _ _)
  choose I' fI g' F' b a1 a2 a3 using fun i : J0 => PT4.Dma.pyr_to (D := k + 3) (Nat.lt_succ_iff.1 (hrd i.out)) (hg i.out) (F i.out) (hF i.out)
  obtain ⟨V, fV, v, s, Θ, e, c1, c2, c3, c4, c5, c6, c7⟩ := core (D := k + 3) (by omega) (PT4.Fdm.W.Sy.famHostW k) ρ ρi S hS Sne hG nfix F' a2 N
  let E : G → ∀ i : J0, I i.out → V := fun g i x => e g i (b i x)
  have Ec : ∀ (g : G) (i i' : J0) (_ : i = i') (A : Type) (p1 : A = I i.out) (p2 : A = I i'.out) (x : A), E g i (cast p1 x) = E g i' (cast p2 x) := by rintro g i _ rfl A p1 p2 x; rfl
  refine ⟨V, fV, v, s, Θ, fun j x => E (hh j) (mk j) (cast (qI j) x), c1, c2, c3, c4, fun j j' ne => ?_, fun h j x => ?_, fun w j => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', h⟩
    obtain ⟨h1, h2⟩ := c6 _ _ _ _ _ _ h
    exact ne (by rw [← hhj j, ← hhj j', h1, h2])
  · show E (hh (h • j)) (mk (h • j)) (cast _ x) = _
    rw [hhm, Ec _ _ _ (mk_s h j) _ _ ((hI h j).trans (qI j)) x]
    show e (h * hh j) (mk j) (b _ (cast _ x)) = (s h : Equiv.Perm V) (e (hh j) (mk j) (b _ (cast _ (cast _ x))))
    rw [c5, cast_cast]
  · have h1 : FaceAs (F (mk j).out ((hh j)⁻¹ • Θ (cl w))).1 w.1 (E (hh j) (mk j)) := PT4.Fd.FaceAs.trans (ε := b (mk j)) (e := e (hh j) (mk j)) (a3 _ _) (c7 w _ _)
    have key : ∀ (h : G) (i j : J) (q : h • i = j) (y : S) (p : I j = I i) (E : I i → V), FaceAs (F i (h⁻¹ • y)).1 w.1 E → FaceAs (F j y).1 w.1 fun x => E (cast p x) := by
      rintro h i _ rfl y p E H
      exact faceAs_cast p (hr h i) (fun x a => by have := hFF h i (h⁻¹ • y) x a; rwa [smul_inv_smul] at this) H
    exact key _ _ _ (hhj j) _ _ _ h1

/-- the identity is a basic map -/
theorem idMap {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : PT4.G.Basic S) : PT4.Equi.BasicMap (S := S) fun y => (y : ν → ℝ) := by
  refine ⟨continuous_subtype_val, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩
  have b1 : PT4.G.Basic {z : ν ⊕ (PEmpty ⊕ ν) → ℝ | (fun n => z (.inl n)) ∈ S} := PT4.Equi.Basic.pull hS _
  have b2 : PT4.G.Basic {z : ν ⊕ (PEmpty ⊕ ν) → ℝ | ∀ n : ν, z ∈ {z : ν ⊕ (PEmpty ⊕ ν) → ℝ | z (.inr (.inr n)) = z (.inl n)}} := PT4.Equi.Basic.iInter fun n =>
    ⟨{MvPolynomial.X (.inr (.inr n)) - MvPolynomial.X (.inl n)}, ∅, by ext z; simp [sub_eq_zero]⟩
  have e : (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (PEmpty.elim : PEmpty → ℝ) y.1) : ν ⊕ (PEmpty ⊕ ν) → ℝ)) = {z | (fun n => z (.inl n)) ∈ S} ∩ {z | ∀ n : ν, z ∈ {z : ν ⊕ (PEmpty ⊕ ν) → ℝ | z (.inr (.inr n)) = z (.inl n)}} := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y.2, fun n => rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, h1⟩, funext fun q => ?_⟩
      rcases q with q | q | q
      · rfl
      · exact q.elim
      · exact (h2 q).symm
  rw [e]; exact PT4.Equi.Basic.inter b1 b2

end PT4.Gf

open Module PT4.G

namespace PT4.Gf

export PT4.G (Real)

open PT4.Syd PT4.GConv

open PU6 (IsPolytope IsCombIso IsProjIso)

/-- A at the state u, B at the state -u -/
noncomputable def FW {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) (u : ℤˣ) (y : SW) : Real g := by
  classical exact if ((u : ℤ) : ℝ) * y.1 () = 1 then A else B

theorem sw_or (y : SW) : y.1 () = 1 ∨ y.1 () = -1 := by
  have h : y.1 () ^ 2 = 1 := y.2
  have h2 : (y.1 () - 1) * (y.1 () + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with q | q
  exacts [.inl (by linarith), .inr (by linarith)]

def yp : SW := ⟨fun _ => 1, one_pow 2⟩

def ym : SW := ⟨fun _ => -1, by show (-1 : ℝ) ^ 2 = 1; norm_num⟩

theorem FW_reg {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) (hA : ∀ i a, ∃ q : ℚ, A.1 i a = q) (hB : ∀ i a, ∃ q : ℚ, B.1 i a = q) (u : ℤˣ) (i a) :
    PT4.G.Reg (Subtype.val : SW → Unit → ℝ) fun y => (FW A B u y).1 i a := by
  obtain ⟨p, hp⟩ := hA i a
  obtain ⟨q, hq⟩ := hB i a
  have e : ∀ y : SW, (FW A B u y).1 i a = if ((u : ℤ) : ℝ) * y.1 () = 1 then (p : ℝ) else q := fun y => by
    unfold FW; split_ifs with h
    exacts [hp, hq]
  refine ⟨MvPolynomial.C ((p + q) / 2) + MvPolynomial.C (((u : ℤ) : ℚ) * (p - q) / 2) * MvPolynomial.X (), 1, fun y => ⟨by simp, (e y).trans ?_⟩⟩
  simp only [map_add, map_mul, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X, div_one, eq_ratCast]
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases sw_or y with h | h <;> rw [h] <;> push_cast <;> norm_num <;> ring

theorem FW_eq {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) (h u : ℤˣ) (y : SW) : FW A B (h * u) (h • y) = FW A B u y := by
  have e : (((h * u : ℤˣ) : ℤ) : ℝ) * (h • y : SW).1 () = ((u : ℤ) : ℝ) * y.1 () := by
    rw [actW_val]; push_cast; have := usq h; linear_combination (((u : ℤ) : ℝ) * y.1 ()) * this
  unfold FW; rw [e]

theorem FW_1p {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) : FW A B 1 yp = A := if_pos (by simp [yp])

theorem FW_1m {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) : FW A B 1 ym = B := if_neg (by simp [ym]; norm_num)

theorem FW_np {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) : FW A B (-1) yp = B := if_neg (by simp [yp]; norm_num)

theorem FW_nm {I : Type} {r : ℕ} {g : I → Fin r → ℝ} (A B : Real g) : FW A B (-1) ym = A := if_pos (by simp [ym])

theorem neg_yp : (-1 : ℤˣ) • yp = ym := Subtype.ext (funext fun u => by rw [actW_val]; simp [yp, ym])

/-- THE KILLING TEST AS A COROLLARY: r an isometry of order two (r = -1, or a reflection, or any other), A and B two realizations with rational coordinates of one polytope of a dimension < d. There is a polytope with the automorphism group {1, s},
exactly two classes, and two disjoint marked faces that s exchanges: the shapes are (A, B) in the class c1 and (B, A) in the class c2, in EVERY realization; r carries a realization in c1 to one in c2 -/
theorem exchange {d : ℕ} (hd : 4 ≤ d) (r : PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) (rr : r * r = 1) (r1 : r ≠ 1) {I : Type} [Finite I] {k : ℕ} (hk : k < d) {g : I → Fin k → ℝ} (hg : IsPolytope g) (A B : Real g)
    (hA : ∀ i a, ∃ q : ℚ, A.1 i a = q) (hB : ∀ i a, ∃ q : ℚ, B.1 i a = q) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e1 e2 : I → V) (c1 c2 : Cls v) (W1 W2 : Real v), N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
      c1 ≠ c2 ∧ (∀ c : Cls v, c = c1 ∨ c = c2) ∧ (∀ i, e2 i = s (e1 i)) ∧ Disjoint (Set.range e1) (Set.range e2) ∧
      (∀ w : Real v, cl w = c1 → FaceAs A.1 w.1 e1 ∧ FaceAs B.1 w.1 e2) ∧ (∀ w : Real v, cl w = c2 → FaceAs B.1 w.1 e1 ∧ FaceAs A.1 w.1 e2) ∧
      cl W1 = c1 ∧ cl W2 = c2 ∧ ∀ a, r (pE (W1.1 a)) = pE (W2.1 (s a)) := by
  classical
  obtain ⟨V, fV, v, s, Θ, e, a1, a2, a3, ⟨W, Wc, W1, W2⟩, a5, a6, a7⟩ := group_faces hd ℤˣ (rhW r rr) (rhW_inj r rr r1) Unit SW SW_basic ⟨fun _ => 1, one_pow 2⟩ actW_basic (rhW_nofix r rr) ℤˣ (fun h j q => mul_eq_right.1 q)
    (fun _ => I) (fun _ => k) (fun _ => g) (fun _ => hk) (fun _ => hg) (fun u => FW A B u) (fun u => FW_reg A B hA hB u) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun h u y i a => congrFun (congrFun (congrArg Subtype.val (FW_eq A B h u y)) i) a) N
  have n1 : (-1 : ℤˣ) ≠ 1 := by decide
  have T : ∀ (w : Real v) y, cl w = Θ.symm y → Θ (cl w) = y := fun w y h => by rw [h, Θ.apply_symm_apply]
  refine ⟨V, fV, v, (s (-1) : PT4.Grp.combAut v), e 1, e (-1), Θ.symm yp, Θ.symm ym, W yp, W ym, a1, a2, fun h => n1 (s.injective ((Subtype.ext h).trans (map_one s).symm)), fun σ => ⟨fun h => ?_, ?_⟩, fun h => ?_, fun c => ?_,
    fun i => (congrArg (fun u : ℤˣ => e u i) (mul_one (-1 : ℤˣ)).symm).trans (a6 (-1) 1 i), a5 1 (-1) n1.symm, fun w h => ⟨?_, ?_⟩, fun w h => ⟨?_, ?_⟩, ?_, ?_, fun a => ?_⟩
  · obtain ⟨u, hu⟩ := s.surjective ⟨σ, h⟩
    have hu : ((s u : PT4.Grp.combAut v) : Equiv.Perm V) = σ := congrArg Subtype.val hu
    rcases Int.units_eq_one_or u with rfl | rfl
    · left; rw [← hu, map_one]; rfl
    · right; exact hu.symm
  · rintro (rfl | rfl)
    exacts [(1 : PT4.Grp.combAut v).2, (s (-1)).2]
  · have h1 := congrFun (congrArg Subtype.val (Θ.symm.injective h)) ()
    have h2 : (1 : ℝ) = -1 := h1
    norm_num at h2
  · rcases sw_or (Θ c) with h | h
    · left; rw [Homeomorph.eq_symm_apply]; exact Subtype.ext (funext fun _ => h)
    · right; rw [Homeomorph.eq_symm_apply]; exact Subtype.ext (funext fun _ => h)
  · have := a7 w 1; rwa [T w _ h, FW_1p] at this
  · have := a7 w (-1); rwa [T w _ h, FW_np] at this
  · have := a7 w 1; rwa [T w _ h, FW_1m] at this
  · have := a7 w (-1); rwa [T w _ h, FW_nm] at this
  · rw [Homeomorph.eq_symm_apply]; exact W1 _
  · rw [Homeomorph.eq_symm_apply]; exact W1 _
  · have := W2 (-1) yp a; rwa [neg_yp, rhW_neg] at this

end PT4.Gf

open Module PT4.G

namespace PT4.Gf

export PT4.G (Real)

open PT4.Syd PT4.GConv PT4.Dim3 PT4Fin

open PU6 (IsPolytope IsCombIso IsProjIso)

end PT4.Gf

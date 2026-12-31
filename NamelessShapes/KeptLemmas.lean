/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The two lemmas for one polygon that the whole group preserves, in the words of the paper: the normal form and the carrier

=== HAND PROOF
**The normal form.** (1) Let n >= 4. The weights `c_k(y) > 0` are the roots of order `2n(n-2)(n-3)` of the products `psi_k` of quotients of squares of determinants of three vertices. Under a projective map with names all `psi_k` change by the factors of the vertices and one common factor. So the vectors `c_k (1, p_k)` go to common multiples of each other.
With these weights the polygon is scaled to a projectively equivalent polygon `F(y)` such that each `g` acts on the vectors `(1, F_k(y))` by a linear map (`FF_tr`). For n = 3 all triangles are equivalent, and F is one fixed triangle.
(2) Let `u_k = (1, cos 2πk/n, sin 2πk/n)` and `B_y z = (1/n) ∑_k ⟨u_k, z⟩ (1, F_k(y))`. The map `B_y` is injective, because the determinants of three vertices of a convex polygon, taken in the cyclic order, have one sign, for `F(y)` and for the regular polygon. It keeps the first coordinate, so `B_y⁻¹ (1, F_k(y)) = (1, q_k(y))`.
If a linear map `A` takes `(1, F_k(y))` to `(1, F_(σk)(gy))`, then `A B_y = B_(gy) t(σ)`; so `q_(σk)(gy) = t(σ) q_k(y)` (`NF_tr`). The polygon `q(y)` is projectively equivalent to `F(y)`, vertex by vertex, so it is a convex polygon with the same edges.
(3) The coordinates of `q` are basic maps. By Lemma 2.2 there is a homeomorphism `ι` from `S` to a basic set `T` such that on `T` the coordinates of `y`, `p` and `c` are regular and a number `κ` with `cos 2πk/n, sin 2πk/n ∈ ℚ(κ)` is a coordinate. So `q ∘ ι⁻¹` is regular on `T`. The set of the points `(y, ι(y), q(y))` is given by the conditions of `T` for the second part and by the equations `y = a/b`, `q = a'/b'` with polynomials in the second part. So it is a basic set (`pull_basic`).

**The carrier.** `kept_carrier` in `KeptCarrier.lean` has the hand proof: the polytope is cut out of the convex hull of `q(y) × {0}` and two copies of a smaller polygon with three cuts at each corner. Here only the words change: the forms of the edges come from the polygon, and `A ∩ B` is the set of the names `e_k`.

=== FIDELITY
* `normal_form` is Lemma 8.17. `IsPolygon n F` says that the points are the vertices of a convex polygon and that each set `{k, k+1}` is an edge; `dact` is the action of the dihedral group of Mathlib on `ℤ/n`. `IsProjIso (p y) (q y) 1` says that a projective map takes the vertex `p_k(y)` to the vertex `q_k(y)` for each `k`. The matrices `t σ` are orthogonal, and they are given by `t(σ) u_k = u_(σk)`, as in the print.
The proof in Lean takes other weights than the print and shows by signs of determinants that `B_y` is injective.
* `carrier_of_polygons` is Lemma 8.18. `GCarrier` is the word "G-carrier" of Section 3 with the clauses (P1) to (P3) and (G1) to (G4), as in Lemma 3.4. The set `S` is any subset of `ℝ^ν` here; the group acts by the homomorphism `isoM (rho.comp (θ, χ))`, which is `g ↦ α(g)` of the text (`alpha_apply`), and `α` is injective because `(θ, χ)` is. The condition (b) on the fixed points is not needed for the carrier; it says that no reflection of the group fixes a point of `S` (`kept_nofix`).
* No cited theorem is a hypothesis.
* The Lean statements were read alone, without comments, proofs and the printed text, and then compared with the print, by AI readers: `normal_form` STRONGER (`S` is any set on which the group acts by basic maps), `carrier_of_polygons` STRONGER (`S` is any set with any action of the group), `alpha_apply` SAME as the display before Lemma 8.18.

=== STATEMENTS
`normal_form` `carrier_of_polygons` `alpha_apply`
-/

open Module Matrix MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV)
open PT4.Ari (Basic)
open PT4.Fp (Reg)
open PT4.Equi (BasicMap)
open PL.N1 (GCarrier)
open PL.N2 (isoM)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon)
open NamelessShapes.Challenge (ActsByBasicMaps IsBasicMap IsBasic)

/-! ## 1. Basic maps from regular functions on a model -/

/-- The point can be added to the values of a basic map. Hand proof: the graph is the old graph with one part repeated. -/
theorem with_point {ν μ : Type} [Finite ν] {S : Set (ν → ℝ)} {P : S → μ → ℝ} (hP : BasicMap P) : BasicMap (S := S) fun y => (Sum.elim y.1 (P y) : ν ⊕ μ → ℝ) := by
  classical
  obtain ⟨Pc, κ, fκ, e, ec, B⟩ := hP
  refine ⟨continuous_pi fun i => ?_, κ, fκ, e, ec, ?_⟩
  · rcases i with i | j
    exacts [(continuous_apply i).comp continuous_subtype_val, (continuous_apply j).comp Pc]
  let u : ν ⊕ (κ ⊕ μ) → ν ⊕ (κ ⊕ (ν ⊕ μ)) := Sum.elim .inl (Sum.elim (fun k => .inr (.inl k)) fun i => .inr (.inr (.inr i)))
  have b2 : PT4.G.Basic {x : ν ⊕ (κ ⊕ (ν ⊕ μ)) → ℝ | ∀ j : ν, x ∈ {x : ν ⊕ (κ ⊕ (ν ⊕ μ)) → ℝ | x (.inr (.inr (.inl j))) = x (.inl j)}} :=
    PT4.Equi.Basic.iInter fun j => ⟨{X (.inr (.inr (.inl j))) - X (.inl j)}, ∅, by ext x; simp [sub_eq_zero]⟩
  have := PT4.Equi.Basic.inter (PT4.Equi.Basic.pull B u) b2
  convert this using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y, funext fun i => by rcases i with i | i | i <;> rfl⟩, fun j => rfl⟩
  · rintro ⟨⟨y, hy⟩, h2⟩
    have e1 : ∀ i, x (u i) = (Sum.elim y.1 (Sum.elim (e y) (P y)) : ν ⊕ (κ ⊕ μ) → ℝ) i := fun i => (congrFun hy i).symm
    refine ⟨y, funext fun i => ?_⟩
    rcases i with i | i | i | i
    · exact (e1 (.inl i)).symm
    · exact (e1 (.inr (.inl i))).symm
    · exact ((h2 i).trans (e1 (.inl i))).symm
    · exact (e1 (.inr (.inr i))).symm

/-- A map that is regular on a model of `S` is a basic map. Hand proof: (3) of the header. -/
theorem pull_basic {ν st J : Type} [Finite ν] [Finite st] [Finite J] {S : Set (ν → ℝ)} {E H : Finset (MvPolynomial st ℚ)} (Ι : S ≃ₜ Basic E H) (hy : ∀ k, Reg E H fun x => (Ι.symm x).1 k)
    {ψ : S → J → ℝ} (hψ : ∀ j, Reg E H fun x => ψ (Ι.symm x) j) : BasicMap ψ := by
  classical
  have ct : ∀ {f : Basic E H → ℝ}, Reg E H f → Continuous f := fun {f} h => PT4.G.Reg.continuous (co := (Subtype.val : Basic E H → st → ℝ)) continuous_subtype_val h
  have rs : ∀ {f : S → ℝ}, Reg E H (fun x => f (Ι.symm x)) → ∃ a b : MvPolynomial st ℚ, ∀ y, aeval (Ι y).1 b ≠ 0 ∧ f y = aeval (Ι y).1 a / aeval (Ι y).1 b := fun {f} h => by
    obtain ⟨a, b, hab⟩ := h
    refine ⟨a, b, fun y => ?_⟩
    have := hab (Ι y)
    simp only [Ι.symm_apply_apply] at this
    exact this
  choose a b hab using fun k => rs (f := fun y => y.1 k) (hy k)
  choose a' b' hab' using fun j => rs (f := fun y => ψ y j) (hψ j)
  refine ⟨continuous_pi fun j => ?_, st, inferInstance, fun y => (Ι y).1, continuous_subtype_val.comp Ι.continuous, ?_⟩
  · have : (fun y => ψ y j) = (fun x => ψ (Ι.symm x) j) ∘ Ι := funext fun y => by simp
    rw [this]; exact (ct (hψ j)).comp Ι.continuous
  let u : st → ν ⊕ (st ⊕ J) := fun i => .inr (.inl i)
  have b0 : PT4.G.Basic (Basic E H) := ⟨E, H, rfl⟩
  have b1 : PT4.G.Basic {x : ν ⊕ (st ⊕ J) → ℝ | ∀ k : ν, x ∈ {x : ν ⊕ (st ⊕ J) → ℝ | x (.inl k) * aeval (x ∘ u) (b k) = aeval (x ∘ u) (a k)}} :=
    PT4.Equi.Basic.iInter fun k => ⟨{X (.inl k) * rename u (b k) - rename u (a k)}, ∅, by ext x; simp [aeval_rename, sub_eq_zero]⟩
  have b2 : PT4.G.Basic {x : ν ⊕ (st ⊕ J) → ℝ | ∀ j : J, x ∈ {x : ν ⊕ (st ⊕ J) → ℝ | x (.inr (.inr j)) * aeval (x ∘ u) (b' j) = aeval (x ∘ u) (a' j)}} :=
    PT4.Equi.Basic.iInter fun j => ⟨{X (.inr (.inr j)) * rename u (b' j) - rename u (a' j)}, ∅, by ext x; simp [aeval_rename, sub_eq_zero]⟩
  have := PT4.Equi.Basic.inter (PT4.Equi.Basic.pull b0 u) (PT4.Equi.Basic.inter b1 b2)
  convert this using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(Ι y).2, fun k => ?_, fun j => ?_⟩
    · show y.1 k * aeval (Ι y).1 (b k) = aeval (Ι y).1 (a k)
      rw [(hab k y).2, div_mul_cancel₀ _ (hab k y).1]
    · show ψ y j * aeval (Ι y).1 (b' j) = aeval (Ι y).1 (a' j)
      rw [(hab' j y).2, div_mul_cancel₀ _ (hab' j y).1]
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨y, hy⟩ : ∃ y, Ι y = ⟨fun n => x (u n), h0⟩ := ⟨Ι.symm ⟨fun n => x (u n), h0⟩, Ι.apply_symm_apply _⟩
    have hy' : (Ι y).1 = x ∘ u := congrArg Subtype.val hy
    refine ⟨y, funext fun i => ?_⟩
    rcases i with k | i | j
    · show y.1 k = x (.inl k)
      have := hab k y
      rw [this.2, div_eq_iff this.1, hy']; exact (h1 k).symm
    · exact congrFun hy' i
    · show ψ y j = x (.inr (.inr j))
      have := hab' j y
      rw [this.2, div_eq_iff this.1, hy']; exact (h2 j).symm

/-! ## 2. The isometries of the plane -/

/-- The point `u_k = (cos 2πk/n, sin 2πk/n)`, a vertex of the regular `n`-gon. -/
noncomputable def regPoint (n : ℕ) (k : ZMod n) : Fin 2 → ℝ := ![Real.cos (2 * Real.pi * k.val / n), Real.sin (2 * Real.pi * k.val / n)]

section
variable {n : ℕ} [NeZero n]

theorem regPoint_eq (k : ZMod n) : regPoint n k = ![cu k, su k] := by
  obtain ⟨a, b⟩ := cs_val k
  have e : 2 * (k.val * (Real.pi / n)) = 2 * Real.pi * k.val / n := by ring
  rw [regPoint, a, b, e]

/-- the matrix of the isometry `t(σ)` -/
noncomputable def turnM : DihedralGroup n → Matrix (Fin 2) (Fin 2) ℝ
  | .r i => !![cu i, -su i; su i, cu i]
  | .sr i => !![cu i, -su i; -su i, -cu i]

theorem turnM_orth (σ : DihedralGroup n) : turnM σ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  rcases σ with i | i <;>
  · have c := cs_sq i
    ext a b; fin_cases a <;> fin_cases b <;> simp [turnM, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination c | ring

theorem turnM_u (σ : DihedralGroup n) (k : ZMod n) : turnM σ *ᵥ regPoint n k = regPoint n (dact n σ k) := by
  rw [regPoint_eq, regPoint_eq]
  rcases σ with i | i
  · rw [dact_r]
    funext a; fin_cases a
    · simp [turnM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cu_add]; ring
    · simp [turnM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, su_add]; ring
  · rw [dact_sr]
    funext a; fin_cases a
    · simp [turnM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, cu_add, cu_neg, su_neg]; ring
    · simp [turnM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, su_add, cu_neg, su_neg]; ring

theorem turn_of_T3 {F F' : ZMod n → Fin 2 → ℝ} {σ : DihedralGroup n} {k k' : ZMod n} (h : fh F' k' = T3 σ (fh F k)) : F' k' = turnM σ *ᵥ F k := by
  have h1 : F' k' 0 = T3 σ (fh F k) 1 := congrFun h 1
  have h2 : F' k' 1 = T3 σ (fh F k) 2 := congrFun h 2
  funext a
  rcases σ with i | i <;> fin_cases a
  all_goals first | (refine h1.trans ?_; simp [T3, turnM, fh, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) | (refine h2.trans ?_; simp [T3, turnM, fh, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

theorem T3_of_turn {F F' : ZMod n → Fin 2 → ℝ} {σ : DihedralGroup n} {k k' : ZMod n} (h : F' k' = turnM σ *ᵥ F k) : fh F' k' = T3 σ (fh F k) := by
  have h1 : F' k' 0 = (turnM σ *ᵥ F k) 0 := congrFun h 0
  have h2 : F' k' 1 = (turnM σ *ᵥ F k) 1 := congrFun h 1
  funext a
  rcases σ with i | i <;> fin_cases a
  all_goals first | rfl | (refine h1.trans ?_; simp [T3, turnM, fh, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) | (refine h2.trans ?_; simp [T3, turnM, fh, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
end

/-! ## 3. The normal form -/

/-- The edges of a list of points in a convex position are faces. -/
theorem polygon_of {n : ℕ} {F : ZMod n → Fin 2 → ℝ} (h : PU6.IsPolytope F) (hE : Edg (fh F)) : IsPolygon n F := by
  refine ⟨h, fun k => ?_⟩
  obtain ⟨f, hf⟩ := hE k
  have e : ∀ m, f ⬝ᵥ fh F m = f 0 + ∑ i, (![f 1, f 2] : Fin 2 → ℝ) i * F m i := fun m => by rw [dot3, Fin.sum_univ_two]; simp [fh]; ring
  refine ⟨f 0, ![f 1, f 2], fun m => by rw [← e]; exact (hf m).1, Set.ext fun m => ?_⟩
  show m = k ∨ m = k + 1 ↔ f 0 + ∑ i, (![f 1, f 2] : Fin 2 → ℝ) i * F m i = 0
  rw [← e]; exact (hf m).2.symm

/-- The normal form of a family `F` that is projectively equivalent to `p`, is regular in the values of a basic map `P`, and on which the group acts by linear maps. Hand proof: (2) and (3) of the header. -/
theorem nf_core {G ν μ : Type} [Group G] [Finite G] [Finite ν] [Finite μ] {S : Set (ν → ℝ)} [MulAction G S] (hG : ActsByBasicMaps G S) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (th : G →* DihedralGroup n) {p F : S → ZMod n → Fin 2 → ℝ}
    (hp : ∀ y, IsPolygon n (p y)) {P : S → μ → ℝ} (hP : BasicMap P)
    (Fr : ∀ (st : Type) (E H : Finset (MvPolynomial st ℚ)) (m : Basic E H → S), (∀ j, Reg E H fun x => P (m x) j) → ∀ k i, Reg E H fun x => F (m x) k i)
    (FE : ∀ y, Edg (fh (F y))) (pe : ∀ y, NamelessShapes.Challenge.IsProjIso (p y) (F y) (Equiv.refl _)) (hF : ∀ (g : G) y, ∃ A : EV 3 ≃ₗ[ℝ] EV 3, ∀ k, A (fh (F y) k) = fh (F (g • y)) (dact n (th g) k)) :
    ∃ q : S → ZMod n → Fin 2 → ℝ, IsBasicMap (fun (y : S) (a : ZMod n × Fin 2) => q y a.1 a.2) ∧ (∀ y, IsPolygon n (q y)) ∧ (∀ y, NamelessShapes.Challenge.IsProjIso (p y) (q y) (Equiv.refl _)) ∧
      ∀ (g : G) k y, q (g • y) (dact n (th g) k) = turnM (th g) *ᵥ q y k := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨κ, hκ, csK⟩ := cs_field n
  obtain ⟨st, fst, E0, H0, act, Ψ, he, ar, Pr⟩ := state_exP hG (with_point hP)
  have bm : ∀ g : G, PT4.Equi.BasicMap (S := Basic E0 H0) fun y => ((g • y : Basic E0 H0) : st → ℝ) := fun g => NamelessShapes.Remarks.regular_isBasicMap ⟨E0, H0, rfl⟩ (ar g)
  obtain ⟨m, T, π, ι, ⟨E1, H1, T1⟩, -, -, -, T5, j, T6⟩ := PL.N1.lem_model bm κ hκ
  have T1 : T = Basic E1 H1 := T1
  subst T1
  have co : ∀ {f : Basic E0 H0 → ℝ}, Reg E0 H0 f → Reg E1 H1 fun x => f (ι.symm x) := fun {f} hf =>
    PT4.G.Reg.comp' (co := (Subtype.val : Basic E1 H1 → Fin m → ℝ)) (co' := (Subtype.val : Basic E0 H0 → st → ℝ)) (m := fun x => ι.symm x) T5 hf
  have QE : ∀ y, Edg (fh (NF (F y))) := fun y => NF_edg hn (FE y)
  have Qp : ∀ y, NamelessShapes.Challenge.IsProjIso (p y) (NF (F y)) (Equiv.refl _) := fun y => by
    obtain ⟨M, a, ha⟩ := pe y
    refine ⟨((M.trans I3).trans (BB hn (FE y)).symm).trans I3.symm, a, fun k => ⟨(ha k).1, ?_⟩⟩
    show I3.symm ((BB hn (FE y)).symm (I3 (M (1, p y k)))) = _
    rw [(ha k).2, map_smul, map_smul, map_smul]
    congr 1
    show I3.symm ((BB hn (FE y)).symm (fh (F y) k)) = _
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq]
    exact (NF_fh hn (FE y) k).symm
  refine ⟨fun y => NF (F y), ?_, fun y => polygon_of (PT4.GConv.proj_poly (hp y).1 (Qp y)) (QE y), Qp, fun g k y => ?_⟩
  · refine pull_basic (Ψ.trans ι) (fun k => co (Pr (.inl k))) fun a => ?_
    exact NF_reg (F := fun x => F (Ψ.symm (ι.symm x))) hn (fun x => FE _) (Fr _ E1 H1 (fun x => Ψ.symm (ι.symm x)) fun j => co (Pr (.inr j))) (fun k => ⟨PL.N1.reg_K T6 (csK k).1, PL.N1.reg_K T6 (csK k).2⟩) a.1 a.2
  · obtain ⟨A, hA⟩ := hF g y
    exact turn_of_T3 (NF_tr hn (FE y) (FE (g • y)) A hA k)

/-- **The normal form.** Words: "Let `p(y)`, `y ∈ S`, be as in Theorem 8.16. There are convex `n`-gons `q(y)` with the vertices `q_k(y) ∈ ℝ²`, `k ∈ ℤ/n`, whose coordinates are basic maps on `S`, such that `q(y)` is projectively equivalent to `p(y)`, vertex by vertex, and `q_(θ(g)k)(gy) = t(θ(g)) q_k(y)` for `g ∈ G`, `k ∈ ℤ/n`, `y ∈ S`."
Here `u_k = (cos 2πk/n, sin 2πk/n)`, and `t(σ) ∈ O(2)` is the map with `t(σ) u_k = u_(σk)`.
Hand proof: see the header.
Fidelity: "as in Theorem 8.16" are the hypotheses `hG`, `hn`, `hp`, `hF`, `eqv`. That `S` is a basic set and not empty is not needed. All coordinates of `q` together are one basic map, which is more than the print says of each coordinate. -/
theorem normal_form {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hG : ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hp : IsBasicMap fun (y : S) (a : ZMod n × Fin 2) => p y a.1 a.2) (hF : ∀ y, IsPolygon n (p y)) (eqv : ∀ (g : G) y, NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) (dact n (th g))) :
    ∃ (t : DihedralGroup n → Matrix.orthogonalGroup (Fin 2) ℝ) (q : S → ZMod n → Fin 2 → ℝ), (∀ σ k, (t σ).1 *ᵥ regPoint n k = regPoint n (dact n σ k)) ∧
      IsBasicMap (fun (y : S) (a : ZMod n × Fin 2) => q y a.1 a.2) ∧ (∀ y, IsPolygon n (q y)) ∧ (∀ y, NamelessShapes.Challenge.IsProjIso (p y) (q y) (Equiv.refl _)) ∧
      ∀ (g : G) k y, q (g • y) (dact n (th g) k) = (t (th g)).1 *ᵥ q y k := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hE : ∀ y, Edg (fh (p y)) := fun y => gon_edg (hF y)
  have hP : BasicMap fun (y : S) (a : ZMod n × Fin 2) => p y a.1 a.2 := hp
  suffices h : ∃ q : S → ZMod n → Fin 2 → ℝ, IsBasicMap (fun (y : S) (a : ZMod n × Fin 2) => q y a.1 a.2) ∧ (∀ y, IsPolygon n (q y)) ∧ (∀ y, NamelessShapes.Challenge.IsProjIso (p y) (q y) (Equiv.refl _)) ∧
      ∀ (g : G) k y, q (g • y) (dact n (th g) k) = turnM (th g) *ᵥ q y k by
    obtain ⟨q, h⟩ := h
    exact ⟨fun σ => ⟨turnM σ, turnM_orth σ⟩, q, turnM_u, h⟩
  by_cases n3 : n = 3
  · subst n3
    have D : ∀ {p : ZMod 3 → Fin 2 → ℝ}, Edg (fh p) → ∀ σ : Equiv.Perm (ZMod 3), d3 (fh p (σ 0)) (fh p (σ 1)) (fh p (σ 2)) ≠ 0 := fun h σ =>
      h.ne hn (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    have map0 : ∀ y, ∃ L : EV 3 ≃ₗ[ℝ] EV 3, ∀ k : ZMod 3, L (fh (p y) k) = fh tri0 k := fun y => tri_map (w := fh (p y)) (w' := fh tri0) (D (hE y) 1) tri0_d
    have E0' : S → Edg (fh tri0) := fun y => by
      obtain ⟨L, hL⟩ := map0 y
      exact (hE y).map L (fun _ => one_pos) fun k => by rw [hL, one_smul]
    refine nf_core hG hn th (F := fun _ => tri0) hF hP (fun st E H m _ k i => ?_) E0' (fun y => ?_) fun g y => ?_
    · have r0 : Reg E H fun _ => (0 : ℝ) := PT4.Fa.Reg.zero
      have r1 : Reg E H fun _ => (1 : ℝ) := PT4.Fa.Reg.one
      have : ∀ k : Fin 3, Reg E H fun _ => tri0 k i := fun k => by fin_cases k <;> fin_cases i <;> first | exact r0 | exact r1
      exact this k
    · obtain ⟨L, hL⟩ := map0 y
      exact ⟨(I3.trans L).trans I3.symm, fun _ => 1, fun k => ⟨one_pos, by
        show I3.symm (L (fh (p y) k)) = _
        rw [hL, one_smul, LinearEquiv.symm_apply_eq]; rfl⟩⟩
    · exact tri_map (w := fh tri0) (w' := fun k => fh tri0 (dact 3 (th g) k)) tri0_d (D (E0' y) (dact 3 (th g)))
  · have m0 : (n - 2) * (n - 3) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    let r : ℕ := 2 * (n * ((n - 2) * (n - 3)))
    have r0 : r ≠ 0 := Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero (NeZero.ne n) m0)
    let c : S → ZMod n → ℝ := fun y k => psi (p y) k ^ ((r : ℝ)⁻¹)
    have c0 : ∀ y k, 0 < c y k := fun y k => Real.rpow_pos_of_pos (psi_pos hn (hE y) k) _
    have hc : ∀ y k, c y k ^ r = psi (p y) k := fun y k => Real.rpow_inv_natCast_pow (psi_pos hn (hE y) k).le r0
    have cc : Continuous c := continuous_pi fun k => (PT4.G.Reg.continuous hP.1 (psi_reg hn hE k)).rpow_const fun y => Or.inl (psi_pos hn (hE y) k).ne'
    refine nf_core hG hn th (F := fun y => FF (p y) (c y)) hF (root_basic hP (psi_reg hn hE) r0 cc c0 hc)
      (fun st E H m h => FF_reg (p := fun x => p (m x)) (c := fun x => c (m x)) (fun k i => h (.inl (k, i))) (fun k => h (.inr k)) hn (fun x => hE _) fun x => c0 _) (fun y => FF_edg hn (hE y) (c0 y)) (fun y => ?_) fun g y => ?_
    · refine ⟨(I3.trans (LL hn (hE y) (c0 y))).trans I3.symm, fun k => Sg (p y) (c y) ⬝ᵥ fh (p y) k, fun k => ⟨Sg_pos hn (hE y) (c0 y) k, ?_⟩⟩
      show I3.symm (LL hn (hE y) (c0 y) (fh (p y) k)) = _
      rw [LL_p, map_smul]
      congr 1
      rw [LinearEquiv.symm_apply_eq]; rfl
    · obtain ⟨M, a, ha⟩ := eqv g y
      have a0 := fun k => (ha k).1
      have hM : ∀ k, ((I3.symm.trans M).trans I3) (fh (p y) k) = a k • fh (p (g • y)) (dact n (th g) k) := fun k => by
        show I3 (M (I3.symm (I3 (1, p y k)))) = _
        rw [LinearEquiv.symm_apply_apply, (ha k).2, map_smul]; rfl
      have q0 : 0 < ∏ l, a l := Finset.prod_pos fun l _ => a0 l
      have la0 : 0 < (∏ l, a l) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos q0 _
      refine FF_tr hn (hE y) (c0 y) (hE (g • y)) (c0 (g • y)) ((I3.symm.trans M).trans I3) la0 hM fun k => ?_
      refine (pow_left_inj₀ (mul_pos (c0 _ _) (a0 k)).le (mul_pos la0 (c0 _ _)).le r0).1 ?_
      have t := psi_tr hn (hE y) (g := th g) ((I3.symm.trans M).trans I3) a0 hM k
      have e1 : ((∏ l, a l) ^ ((n : ℝ)⁻¹)) ^ r = ((∏ l, a l) ^ 2) ^ ((n - 2) * (n - 3)) := by
        rw [show r = n * (2 * ((n - 2) * (n - 3))) by simp only [r]; ring, pow_mul, Real.rpow_inv_natCast_pow q0.le (NeZero.ne n), pow_mul]
      rw [mul_pow, mul_pow, hc, hc, e1, ← t, mul_comm]

/-! ## 4. The carrier -/

/-- The homomorphism of the carrier is `α`: the matrix `t(θ(g))` on the first two coordinates, and the last two coordinates stay or are exchanged. Hand proof: the matrix is written out. -/
theorem alpha_apply {n : ℕ} [NeZero n] (σ : DihedralGroup n) (e : ℤˣ) (x : Fin 2 → ℝ) (a b : ℝ) :
    ((rho (σ, e)).1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ ![x 0, x 1, a, b] = ![(turnM σ *ᵥ x) 0, (turnM σ *ᵥ x) 1, if e = 1 then a else b, if e = 1 then b else a] := by
  have k : ∀ i, (tt (σ, e) *ᵥ (![x 0, x 1, a, b] : Fin 4 → ℝ)) i = (![(turnM σ *ᵥ x) 0, (turnM σ *ᵥ x) 1, if e = 1 then a else b, if e = 1 then b else a] : Fin 4 → ℝ) i := fun i => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases σ with j | j <;>
    · refine (congrFun (BM_vec _ _ _ _ _ _ _ _ _ _) i).trans ?_
      fin_cases i <;> simp [turnM, sa, sb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact funext k

/-- **The carrier with the polygon.** Words: "Let (b) hold, and let `q(y)`, `y ∈ S`, be convex `n`-gons with regular coordinates and with `q_(θ(g)k)(gy) = t(θ(g)) q_k(y)`. There is a `G`-carrier `X_y` over `S` with vertices `e_k`, `k ∈ ℤ/n`, outside `V₀` such that `g e_k = e_(θ(g)k)` and `(X_y)_(e_k) = (q_k(y), 0, 0)`, and with two facets `A` and `B` such that `A ∩ B = {e_k : k ∈ ℤ/n}`."
Hand proof: see the header.
Fidelity: `G` acts on `ℝ⁴` by `α(g)`, which is `isoM (rho.comp (θ, χ))` (`alpha_apply`). Of (b) only the clause that `(θ, χ)` is injective is needed. `S` is any set of points on which the coordinates of `q` are regular; the print has the closed set `S` of its reductions. -/
theorem carrier_of_polygons {G ν : Type} [Group G] [Finite G] {S : Set (ν → ℝ)} [MulAction G S] {n : ℕ} [NeZero n] (hn : 3 ≤ n) (th : G →* DihedralGroup n) (ch : G →* ℤˣ) (hi : Function.Injective fun g => (th g, ch g))
    (q : S → ZMod n → Fin 2 → ℝ) (hq : ∀ y, IsPolygon n (q y)) (rq : ∀ k i, NamelessShapes.Challenge.IsRegular fun y => q y k i) (eq : ∀ (g : G) k y, q (g • y) (dact n (th g) k) = turnM (th g) *ᵥ q y k) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : S → V → Fin 4 → ℝ) (V0 : Set V) (e : ZMod n → V) (A B : Set V),
      GCarrier (isoM (rho.comp (th.prod ch))) S pm X V0 ∧ Function.Injective e ∧ (∀ k, e k ∉ V0) ∧ (∀ g k, pm g (e k) = e (dact n (th g) k)) ∧ (∀ y k, X y (e k) = ![q y k 0, q y k 1, 0, 0]) ∧
      (∀ y, NamelessShapes.Challenge.IsFacet (X y) A ∧ NamelessShapes.Challenge.IsFacet (X y) B) ∧ A ∩ B = Set.range e := by
  have := Fintype.ofFinite G
  obtain ⟨V, fV, pm, X, V0, e, A, B, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := kept_carrier hn th ch hi (fun y => (gon_edg (hq y)).pd hn) rq fun g y k => T3_of_turn (eq g k y)
  refine ⟨V, fV, pm, X, V0, e, A, B, h1, h2, h3, h5, h4, h6, Set.ext fun v => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := h8 v h.1 h.2; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact h7 k

end NamelessShapes.KeptExact

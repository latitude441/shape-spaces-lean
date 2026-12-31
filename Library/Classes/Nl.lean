/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.NlSpan
public import Library.Classes.NlCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
For each k >= 1 A 4-polytope with exactly k classes of realizations when the names of the vertices are forgotten.
`k_classes_nameless`: for each k >= 1 and each N there are a finite set V with more than N elements and k polytopes Q_1, .., Q_k in R^4 with the vertex set V, all with one face lattice, such that for i ≠ j NO projective transformation carries the vertex set of Q_i to that of Q_j, by any bijection of the vertices, and each polytope that is combinatorially equivalent to Q_i is projectively equivalent (by some bijection) to exactly one Q_j.
A projective equivalence of Q_s and Q_s' by a bijection sigma is a linear isomorphism Phi of R^5 with Phi(v) = l(v) v'(sigma v), l > 0, on the vertex vectors.
So also the rows and caps go to rows and caps.
(B) `third`: the caps cD(3j), 1 <= j <= J, have one height, so their differences are in the plane T spanned by e_0 and e_1 (forms of degree <= 1 in the column variable). Their images also have one height. At most R + 5(4|X'|+2) images are not column caps with standard la, mu. Two standard images of one height have equal la and mu; so Phi has equal factors there and the coordinate 2 of the images is equal. Three such j give that the coordinate 2 of Phi is 0 on T.
(D) `XS_ne`: for s < s' <= K the further column at the place P_s is P_s + 14/19 in the system s and P_s + 7/17 in the system s'. So X = X' forces s = s'.

3. Hand proof as Lean uses it Notation: n = N1+c+101 columns f_0 = 0 < .. < f_(n-1) = L = N1+100; m = M1+101 rows; q caps of the system; R = 9m + q (rows, system caps, and at most 8m codes for the caps of C0 that are not column caps). Column caps: cdom(t,s), cD(i), cX(i). The vector of a cap is (*, -2 la c, la, -2 mu d, mu), d = height of its centre; the vector of a column side is (pp, -qq, 1, 0, 0) up to sign, pp and qq the product and the sum of its two columns.
(0) A projective equivalence by a bijection sigma of the vertices is a linear isomorphism Phi of R^5 with Phi(v) = l(v) v'(sigma v), l(v) > 0 (`lin`).
(A) Phi carries column vectors to multiples of column vectors (`toCols`, `cols`). Let P, Q be the coordinates 3, 4 of Phi on the space W1 of the column sides. A form on W1 that is not 0 is 0 on at most two sides, because three different sides of a polygon are linearly independent (`indep3`, `two`). Suppose that a column goes to a vertex that is not a column. Then Q is not 0. For a direction (u,v) of coordinates 3, 4 the form vP - uQ is 0 on all columns with an image in this direction and on all columns with a column as image.
- If one of these forms is 0, all images outside the columns have one direction, and at most two columns have a column as image. Column caps of one height d have one kind, and their numbers are equal or differ by at least 2 (`kd_eq`: the heights encode t mod 2, i mod 3, i mod 4). So n <= 2 + R + n/2 + 1.
- If no form is 0, each direction has at most two columns, and there are at most R + 400 directions: n <= 2(R + 401). Both are false for the given N1. So columns go to columns, and rows and caps go to rows and caps (`rest`).
(B) Coordinate 2 of Phi is 0 on T = span(e_0, e_1) (`third`). Take the caps cD(3j), 1 <= j <= J = R + 5(4c+2) + 3; they have one height M1+15 and their differences are in T. By (A), Phi(T) is in W1, so all images have one direction and equal coordinate 4. At most R + 5(4c+2) images are not column caps at integer columns with integer neighbours (`bad`; `ncl`: at most 2c+1 sides are not of the form {x, x+1}). The other images, at least three, have one kind, so equal la and mu (`lm_eq`), so equal factors and equal coordinate 2. Three numbers j force the two coefficients of the form on T to be 0 (`tang`).
(C) So Phi on the column sides is a constant kappa times an affine map of (pp, qq). On sides {x, x+1} we have qq^2 - 4pp = 1. At least 5 such sides have an image of the same form; the condition is a polynomial of degree 4 in x, so it is an identity: qq' = B0 + B2 qq, pp' = A0 + B2^2 pp + (B0 B2/2) qq, 4 A0 = B0^2 + B2^2 - 1, and qq'^2 - 4pp' - 1 = B2^2 (qq^2 - 4pp - 1) for all sides. The closing side {0, L} has the value L^2 > 1 and all others at most 1, so it goes to the closing side and B2 = 1 or -1. B2 = 1: the map is the identity, so each x in X is a column of the second model, hence in X'. B2 = -1: the map is x -> L - x; for x in X the number L - x is in X', but x < L/2 and L - x < L/2, a contradiction. So X = X' (`plane`, `same_X`).
(D) For s < s' <= K the further column at the place P_s = 27+36s is P_s + 14/19 in the system s and P_s + 7/17 in the system s' (`XS_ne`). So the k models are pairwise not equivalent by any bijection (`QQ_nameless`).

Notes on the statements. `PU6.IsPolytope`, `PU6.IsCombIso`, `PU6.IsProjIso`, `PU6.CombEquiv`, `PU6.ProjEquiv` are the definitions. `ProjEquiv v w` is: there is a bijection sigma of the vertices with IsProjIso v w sigma. Projective transformations may reverse the orientation. No hypothesis.

=== STATEMENTS
* lin, cod, key, half, cols, rest, cv, Gd, bad, third, same_X, XS_ne, QQ_nameless, k_classes_nameless : Words. A 4-polytope is given by the finite list of its vertices: points v_i of R^4 in convex position (each point is a vertex, no point twice) that span R^4 affinely; the index i is the name of the vertex. A face is the set of the names of the vertices on which an affine form that is >= 0 on all vertices is 0. A facet is a face of dimension 3. "v is projectively equivalent to w by s", s a bijection of the names: a projective map defined on the whole first polytope (positive factors) carries each v_i to w_s(i); reflections are allowed. v is projectively unique if for EVERY 4-polytope w and EVERY isomorphism s of the face lattice of v onto that of w, v is projectively equivalent to w by s.
* gv3 : Coordinates 3 and 4 of a cap
* par_iff : Two column caps have the same direction if and only if the heights are equal
* good_eq : Two standard column caps of the same direction have the same la and mu
-/

/-! # Classes: nl

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Nls

section

variable {ι : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell}

/-- a projective equivalence by any bijection is a linear map of the vertex vectors -/
theorem lin (hA : Sys0 N1 M1 X C) (hA' : Sys0 N1 M1 X' C') (h : X.card = c) (h' : X'.card = c) {σ : VV ι N1 M1 c ≃ VV ι N1 M1 c}
    (hq : PU6.IsProjIso (Qc N1 M1 c X C h) (Qc N1 M1 c X' C' h') σ) :
    ∃ (Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) (l : VV ι N1 M1 c → ℝ), Function.Injective Φ ∧ (∀ v, 0 < l v) ∧ ∀ v, Φ (gv N1 M1 c X C v) = l v • gv N1 M1 c X' C' (σ v) := by
  obtain ⟨θ, ρ, k1⟩ := chart_c hA h
  obtain ⟨θ', ρ', k2⟩ := chart_c hA' h'
  obtain ⟨g, k, hg⟩ := hq
  refine ⟨θ'.toLinearMap ∘ₗ g.toLinearMap ∘ₗ θ.symm.toLinearMap, fun v => ρ v * k v / ρ' (σ v), ?_, fun v => div_pos (mul_pos (k1 v).1 (hg v).1) (k2 (σ v)).1, fun v => ?_⟩
  · intro x y e
    exact θ.symm.injective (g.injective (θ'.injective e))
  have a := (k1 v).2
  have b := (k2 (σ v)).2
  have p := (k2 (σ v)).1.ne'
  show (θ'.toLinearMap ∘ₗ g.toLinearMap ∘ₗ θ.symm.toLinearMap) (gv N1 M1 c X C v) = (ρ v * k v / ρ' (σ v)) • gv N1 M1 c X' C' (σ v)
  rw [a, map_smul]
  show ρ v • θ' (g (θ.symm (θ ((1 : ℝ), Qc N1 M1 c X C h v)))) = _
  rw [θ.symm_apply_apply, (hg v).2, map_smul, b, smul_smul, smul_smul]
  congr 1
  field_simp

/-! ## 2. Codes of the rows and caps -/
/-- the vertices that are not columns -/
abbrev YY (ι : Type) (N1 M1 c : ℕ) : Type := ZMod (mm M1) ⊕ (ι ⊕ {d : Ix0 // d.Ok N1 M1 c})

/-- codes of the rows, the caps of the system and the caps C0 that are not column caps -/
abbrev RR (ι : Type) (M1 : ℕ) : Type := ZMod (mm M1) ⊕ (ι ⊕ (Fin 8 × Fin (M1 + 101)))

theorem card_RR [Fintype ι] : Fintype.card (RR ι M1) = 9 * (M1 + 101) + Fintype.card ι := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, mm]; ring

/-- the code of a vertex that is not a column -/
def cod : YY ι N1 M1 c → RR ι M1 ⊕ (Fin 5 × ℕ)
  | .inl r => .inl (.inl r)
  | .inr (.inl i) => .inl (.inr (.inl i))
  | .inr (.inr d) => match kd d.1 with
    | none => .inl (.inr (.inr (rk M1 d.1)))
    | some p => .inr p

theorem cod_inl {y : YY ι N1 M1 c} {r : RR ι M1} (h : cod y = .inl r) : ∀ y' : YY ι N1 M1 c, cod y' = .inl r → y = y' := by
  intro y' h'
  rcases y with a | a | a <;> rcases y' with b | b | b
  · simp only [cod, Sum.inl.injEq] at h h'; subst h; simpa using h'.symm
  · simp only [cod, Sum.inl.injEq] at h h'; subst h; simp at h'
  · simp only [cod] at h h'; rcases e : kd b.1 with _ | p <;> simp only [e, Sum.inl.injEq, reduceCtorEq] at h h'; subst h; simp at h'
  · simp only [cod, Sum.inl.injEq] at h h'; subst h; simp at h'
  · simp only [cod, Sum.inl.injEq] at h h'; subst h; simpa using h'.symm
  · simp only [cod] at h h'; rcases e : kd b.1 with _ | p <;> simp only [e, Sum.inl.injEq, reduceCtorEq] at h h'; subst h; simp at h'
  · simp only [cod] at h h'; rcases e : kd a.1 with _ | p <;> simp only [e, Sum.inl.injEq, reduceCtorEq] at h h'; subst h; simp at h'
  · simp only [cod] at h h'; rcases e : kd a.1 with _ | p <;> simp only [e, Sum.inl.injEq, reduceCtorEq] at h h'; subst h; simp at h'
  · simp only [cod] at h h'
    rcases e : kd a.1 with _ | p <;> rcases e' : kd b.1 with _ | p' <;> simp only [e, e', Sum.inl.injEq, reduceCtorEq] at h h'
    subst h
    simp only [Sum.inr.injEq] at h'
    rw [Subtype.ext (rk_inj a.2 b.2 e e' h'.symm)]

theorem cod_inr {y : YY ι N1 M1 c} {p : Fin 5 × ℕ} (h : cod y = .inr p) : ∃ d : {d : Ix0 // d.Ok N1 M1 c}, y = .inr (.inr d) ∧ kd d.1 = some p := by
  rcases y with a | a | a
  · simp [cod] at h
  · simp [cod] at h
  · refine ⟨a, rfl, ?_⟩
    simp only [cod] at h
    rcases e : kd a.1 with _ | q <;> simp only [e, reduceCtorEq, Sum.inr.injEq] at h
    rw [h]

theorem cod_inj : Function.Injective (cod : YY ι N1 M1 c → _) := by
  intro y y' e
  rcases k : cod y with r | p
  · exact cod_inl k y' (e ▸ k)
  · obtain ⟨d, rfl, h1⟩ := cod_inr k
    obtain ⟨d', rfl, h2⟩ := cod_inr (e ▸ k : cod y' = .inr p)
    rw [Subtype.ext (kd_inj h1 h2)]

/-- twice the height, minus 2 M1 -/
def hgh : YY ι N1 M1 c → Fin 400
  | .inr (.inr d) => ⟨min (e2 N1 M1 c d.1 - 2 * M1) 399, by omega⟩
  | _ => 0

/-- the key of the direction -/
def key (y : YY ι N1 M1 c) : RR ι M1 ⊕ Fin 400 := match cod y with
  | .inl r => .inl r
  | .inr _ => .inr (hgh y)

/-- the code with half the number -/
def half (y : YY ι N1 M1 c) : RR ι M1 ⊕ ℕ := match cod y with
  | .inl r => .inl r
  | .inr p => .inr (p.2 / 2)

/-- coordinates 3 and 4 of a cap -/
theorem gv3 (d : {d : Ix0 // d.Ok N1 M1 c}) : gv N1 M1 c X C (.inr (.inr (.inr d))) 3 = -2 * (cap0 N1 M1 X d.1).mu * (cap0 N1 M1 X d.1).d := rfl

theorem gv4 (d : {d : Ix0 // d.Ok N1 M1 c}) : gv N1 M1 c X C (.inr (.inr (.inr d))) 4 = (cap0 N1 M1 X d.1).mu := rfl

theorem gv2 (d : {d : Ix0 // d.Ok N1 M1 c}) : gv N1 M1 c X C (.inr (.inr (.inr d))) 2 = (cap0 N1 M1 X d.1).la := rfl

theorem gv4_ne (hA : Sys0 N1 M1 X C) (y : YY ι N1 M1 c) : gv N1 M1 c X C (.inr y) 4 ≠ 0 := by
  rcases y with r | i | d
  · show side (mm M1) (fun k => (k : ℝ)) r.val 2 ≠ 0
    unfold side; split_ifs <;> simp
  · exact (hA.ell i).2.1.ne'
  · rw [gv4]; exact (mu_pos1 _).ne'

/-- two column caps have the same direction if and only if the heights are equal -/
theorem par_iff (h : X.card = c) {d d' : {d : Ix0 // d.Ok N1 M1 c}} (k : (kd d.1).isSome) (k' : (kd d'.1).isSome) :
    gv N1 M1 c X C (.inr (.inr (.inr d))) 3 * gv N1 M1 c X C (.inr (.inr (.inr d'))) 4 = gv N1 M1 c X C (.inr (.inr (.inr d'))) 3 * gv N1 M1 c X C (.inr (.inr (.inr d))) 4 ↔
      e2 N1 M1 c d.1 = e2 N1 M1 c d'.1 := by
  have a := cen (N1 := N1) (M1 := M1) (X := X) d.1 k
  have a' := cen (N1 := N1) (M1 := M1) (X := X) d'.1 k'
  rw [h] at a a'
  rw [gv3, gv3, gv4, gv4]
  have p := (mu_pos1 (N1 := N1) (M1 := M1) (X := X) d.1).ne'
  have p' := (mu_pos1 (N1 := N1) (M1 := M1) (X := X) d'.1).ne'
  constructor
  · intro e
    have : (e2 N1 M1 c d.1 : ℝ) = e2 N1 M1 c d'.1 := by
      rw [← a, ← a']
      apply mul_left_cancel₀ (mul_ne_zero p p')
      linear_combination -e
    exact_mod_cast this
  · intro e
    rw [e] at a
    linear_combination -(cap0 N1 M1 X d.1).mu * (cap0 N1 M1 X d'.1).mu * (a - a')

theorem key_par (h : X.card = c) (y y' : YY ι N1 M1 c) (e : key y = key y') :
    gv N1 M1 c X C (.inr y) 3 * gv N1 M1 c X C (.inr y') 4 = gv N1 M1 c X C (.inr y') 3 * gv N1 M1 c X C (.inr y) 4 := by
  unfold key at e
  rcases k : cod y with r | p <;> rcases k' : cod y' with r' | p' <;> simp only [k, k', Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e; rw [cod_inl k y' k']
  · obtain ⟨d, rfl, h1⟩ := cod_inr k
    obtain ⟨d', rfl, h2⟩ := cod_inr k'
    rw [par_iff h (by rw [h1]; rfl) (by rw [h2]; rfl)]
    have b := e2_bd (N1 := N1) (M1 := M1) c d.1 (by rw [h1]; rfl)
    have b' := e2_bd (N1 := N1) (M1 := M1) c d'.1 (by rw [h2]; rfl)
    simp only [hgh, Fin.mk.injEq] at e
    omega

theorem half_par (h : X.card = c) (y y' : YY ι N1 M1 c)
    (q : gv N1 M1 c X C (.inr y) 3 * gv N1 M1 c X C (.inr y') 4 = gv N1 M1 c X C (.inr y') 3 * gv N1 M1 c X C (.inr y) 4) (e : half y = half y') : y = y' := by
  unfold half at e
  rcases k : cod y with r | p <;> rcases k' : cod y' with r' | p' <;> simp only [k, k', Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e; exact cod_inl k y' k'
  · obtain ⟨d, rfl, h1⟩ := cod_inr k
    obtain ⟨d', rfl, h2⟩ := cod_inr k'
    rw [par_iff h (by rw [h1]; rfl) (by rw [h2]; rfl)] at q
    obtain ⟨a, b⟩ := kd_eq h1 h2 q
    have : p = p' := Prod.ext a (b e)
    subst this
    rw [Subtype.ext (kd_inj h1 h2)]

theorem half_bd (y : YY ι N1 M1 c) (i : ℕ) (e : half y = .inr i) : i < (N1 + c + 100 + 1) / 2 + 1 := by
  unfold half at e
  rcases k : cod y with r | p <;> simp only [k, Sum.inr.injEq, reduceCtorEq] at e
  obtain ⟨d, rfl, h1⟩ := cod_inr k
  have := kd_bd d.2 h1
  omega

/-! ## 3. Columns go to columns -/
/-- the space of the column sides in R^5 -/
def em : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun a := ![a 0, a 1, a 2, 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

theorem colu_c (hA : Sys0 N1 M1 X C) (h : X.card = c) : Colu (N1 + c + 100 + 1) ((N1 : ℝ) + 100) X (col N1 X) := by
  subst h; exact colu hA.hX

variable {σ : VV ι N1 M1 c ≃ VV ι N1 M1 c} {Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {l : VV ι N1 M1 c → ℝ}

/-- step (A) -/
theorem cols [Fintype ι] (hA : Sys0 N1 M1 X C) (hA' : Sys0 N1 M1 X' C') (h : X.card = c) (h' : X'.card = c) (hl : ∀ v, 0 < l v)
    (H : ∀ v, Φ (gv N1 M1 c X C v) = l v • gv N1 M1 c X' C' (σ v)) (big : 2 * (9 * (M1 + 101) + Fintype.card ι) + 1000 ≤ N1) (t : ZMod (N1 + c + 100 + 1)) :
    ∃ t', σ (.inl t) = .inl t' := by
  refine toCols (R := RR ι M1) (fun t => side (N1 + c + 100 + 1) (col N1 X) t.val) (fun ψ hψ S hS => two (colu_c hA h) ψ hψ S hS)
    (LinearMap.proj 3 ∘ₗ Φ ∘ₗ em) (LinearMap.proj 4 ∘ₗ Φ ∘ₗ em) (fun t => σ (.inl t)) (fun a b e => Sum.inl_injective (σ.injective e)) (fun t => l (.inl t)) (fun t => (hl _).ne')
    (fun y => gv N1 M1 c X' C' (.inr y) 3) (fun y => gv N1 M1 c X' C' (.inr y) 4) (gv4_ne hA') ?_ ?_ key (key_par h') half half_bd (half_par h') (by rw [card_RR]; omega) t
  · intro t t' e
    have k := H (.inl t)
    rw [e] at k
    constructor
    · show Φ (gv N1 M1 c X C (.inl t)) 3 = 0
      rw [k]; show l _ * (0 : ℝ) = 0; ring
    · show Φ (gv N1 M1 c X C (.inl t)) 4 = 0
      rw [k]; show l _ * (0 : ℝ) = 0; ring
  · intro t y e
    have k := H (.inl t)
    rw [e] at k
    constructor
    · show Φ (gv N1 M1 c X C (.inl t)) 3 = _
      rw [k]; rfl
    · show Φ (gv N1 M1 c X C (.inl t)) 4 = _
      rw [k]; rfl

/-- rows and caps go to rows and caps -/
theorem rest (hc : ∀ t, ∃ t', σ (.inl t) = .inl t') (y : YY ι N1 M1 c) : ∃ y', σ (.inr y) = .inr y' := by
  choose τ hτ using hc
  have i : Function.Injective τ := fun a b e => Sum.inl_injective (σ.injective (by rw [hτ, hτ, e]))
  have s := Finite.surjective_of_injective i
  rcases e : σ (.inr y) with t' | y'
  · obtain ⟨t, rfl⟩ := s t'
    rw [← hτ] at e
    exact absurd (σ.injective e) (by simp)
  · exact ⟨y', rfl⟩

/-! ## 4. The third coordinate -/
/-- the vector of the cap cD (3 j) -/
noncomputable def cv (M1 j : ℕ) : Fin 5 → ℝ := (eD (3 * j) (M1 + 15)).vec

theorem cv_eq {j : ℕ} (o : (Ix0.cD (3 * j)).Ok N1 M1 c) (hj : 3 * j + 4 ≤ N1) : gv N1 M1 c X C (.inr (.inr (.inr ⟨.cD (3 * j), o⟩))) = cv M1 j := by
  show (cap0 N1 M1 X (.cD (3 * j))).vec = _
  have : PC N1 M1 (3 * j) = M1 := by unfold PC; rw [ite_eq_right (by omega)]
  simp only [cap0, cv, this, show 3 * j % 3 = 0 by omega]
  push_cast; norm_num

theorem cv_sub (M1 i j : ℕ) : cv M1 i - cv M1 j = (((3 * (i : ℝ) + 1 / 2) ^ 2 - (3 * (j : ℝ) + 1 / 2) ^ 2) / 2) • em ![1, 0, 0] - ((3 * (i : ℝ) + 1 / 2) - (3 * (j : ℝ) + 1 / 2)) • em ![0, 1, 0] := by
  ext k; fin_cases k <;> simp [cv, eD, Ell.vec, em] <;> ring

/-- a column cap with standard numbers -/
def Gd (N1 M1 c : ℕ) (X : Finset ℝ) (y : YY ι N1 M1 c) : Prop := ∃ d p, y = .inr (.inr d) ∧ kd d.1 = some p ∧ Std N1 X d.1

open Classical in
/-- few codes belong to vertices that are not standard column caps -/
theorem bad [Fintype ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) (S : Finset ℕ) (y : ℕ → YY ι N1 M1 c) (hy : Set.InjOn y S) (hb : ∀ j ∈ S, ¬ Gd N1 M1 c X (y j)) :
    S.card ≤ 9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) := by
  have cu := colu_c hA h
  let n := N1 + c + 100 + 1
  let Z := ((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t) ∪ (((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t).image fun t => t + 1)
  have cZ : Z.card ≤ 4 * c + 2 := by
    have a := Finset.card_union_le ((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t) (((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t).image fun t => t + 1)
    have b := Finset.card_image_le (s := (Finset.range n).filter fun t => ¬ Cl n (col N1 X) t) (f := fun t => t + 1)
    have d := ncl cu
    rw [h] at d
    change ((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t).card ≤ _ at d
    show (_ ∪ _ : Finset ℕ).card ≤ _
    omega
  let T : Finset (RR ι M1 ⊕ (Fin 5 × ℕ)) := (Finset.univ : Finset (RR ι M1)).disjSum ((Finset.univ : Finset (Fin 5)) ×ˢ Z)
  have cT : T.card ≤ 9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) := by
    simp only [T, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [card_RR]; omega
  refine (Finset.card_le_card_of_injOn (t := T) (fun j => cod (y j)) (fun j hj => ?_) (fun a ha b hb' e => hy ha hb' (cod_inj e))).trans cT
  show cod (y j) ∈ T
  rcases k : cod (y j) with r | p
  · exact Finset.mem_disjSum.2 (Or.inl ⟨r, Finset.mem_univ _, rfl⟩)
  · refine Finset.mem_disjSum.2 (Or.inr ⟨p, Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
    obtain ⟨d, e1, e2⟩ := cod_inr k
    have ns : ¬ Std N1 X d.1 := fun q => hb j hj ⟨d, p, e1, e2, q⟩
    obtain ⟨d, od⟩ := d
    rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> simp only [kd, Option.some.injEq, reduceCtorEq] at e2 <;> subst e2 <;> simp only [Std, not_true_eq_false] at ns
    simp only [Ix0.Ok] at od
    show t ∈ Z
    by_contra q
    simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, not_or, not_and, not_not, not_exists] at q
    have q1 := q.1 (by omega)
    have q2 : Cl n (col N1 X) (t - 1) := by
      by_contra w
      exact q.2 (t - 1) ⟨by omega, w⟩ (by omega)
    have q3 := q2.2
    rw [Nat.sub_add_cancel od.1] at q3
    exact ns ⟨q3, q1.2⟩

/-- two standard column caps of the same direction have the same la and mu -/
theorem good_eq (h : X.card = c) {y y' : YY ι N1 M1 c} (g : Gd N1 M1 c X y) (g' : Gd N1 M1 c X y')
    (q : gv N1 M1 c X C (.inr y) 3 * gv N1 M1 c X C (.inr y') 4 = gv N1 M1 c X C (.inr y') 3 * gv N1 M1 c X C (.inr y) 4) :
    gv N1 M1 c X C (.inr y) 2 = gv N1 M1 c X C (.inr y') 2 ∧ gv N1 M1 c X C (.inr y) 4 = gv N1 M1 c X C (.inr y') 4 := by
  obtain ⟨d, p, rfl, h1, s1⟩ := g
  obtain ⟨d', p', rfl, h2, s2⟩ := g'
  rw [par_iff h (by rw [h1]; rfl) (by rw [h2]; rfl)] at q
  obtain ⟨a, -⟩ := kd_eq h1 h2 q
  have b := lm_eq (M1 := M1) h1 s1
  have b' := lm_eq (M1 := M1) h2 s2
  rw [gv2, gv2, gv4, gv4, b.1, b.2, b'.1, b'.2, a]
  exact ⟨rfl, rfl⟩

/-- step (B) -/
theorem third [Fintype ι] (hA' : Sys0 N1 M1 X' C') (h' : X'.card = c) (hl : ∀ v, 0 < l v)
    (H : ∀ v, Φ (gv N1 M1 c X C v) = l v • gv N1 M1 c X' C' (σ v)) (big : 3 * (9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) + 3) + 4 ≤ N1)
    (hr : ∀ y : YY ι N1 M1 c, ∃ y', σ (.inr y) = .inr y') (z3 : ∀ w, Φ (em w) 3 = 0) (z4 : ∀ w, Φ (em w) 4 = 0) :
    Φ (em ![1, 0, 0]) 2 = 0 ∧ Φ (em ![0, 1, 0]) 2 = 0 := by
  classical
  let J := 9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) + 3
  have ex : ∀ j, j ∈ Finset.Icc 1 J → ∃ (y : YY ι N1 M1 c) (m : ℝ), m ≠ 0 ∧ Φ (cv M1 j) = m • gv N1 M1 c X' C' (.inr y) ∧ ∀ o, σ (.inr (.inr (.inr ⟨.cD (3 * j), o⟩))) = .inr y := by
    intro j hj
    have b := Finset.mem_Icc.1 hj
    have hj4 : 3 * j + 4 ≤ N1 := by simp only [J] at b; omega
    have o : (Ix0.cD (3 * j)).Ok N1 M1 c := by simp only [Ix0.Ok]; omega
    obtain ⟨y, hy⟩ := hr (.inr (.inr ⟨.cD (3 * j), o⟩))
    refine ⟨y, l (.inr (.inr (.inr ⟨.cD (3 * j), o⟩))), (hl _).ne', ?_, fun _ => hy⟩
    rw [← hy, ← H, cv_eq o hj4]
  choose! y m hm hy hs using ex
  have inj : Set.InjOn y (Finset.Icc 1 J : Finset ℕ) := by
    intro a ha b hb e
    have ba := Finset.mem_Icc.1 ha
    have bb := Finset.mem_Icc.1 hb
    have oa : (Ix0.cD (3 * a)).Ok N1 M1 c := by simp only [Ix0.Ok, J] at *; omega
    have ob : (Ix0.cD (3 * b)).Ok N1 M1 c := by simp only [Ix0.Ok, J] at *; omega
    have k := σ.injective ((hs a ha oa).trans ((congrArg Sum.inr e).trans (hs b hb ob).symm))
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Ix0.cD.injEq] at k
    omega
  have cG : 2 < ((Finset.Icc 1 J).filter fun j => Gd N1 M1 c X' (y j)).card := by
    have a := bad hA' h' ((Finset.Icc 1 J).filter fun j => ¬ Gd N1 M1 c X' (y j)) y (fun a ha b hb e => inj (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 e) (fun j hj => (Finset.mem_filter.1 hj).2)
    have b := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 J) (fun j => Gd N1 M1 c X' (y j))
    rw [Nat.card_Icc] at b
    simp only [J] at a b ⊢
    omega
  have df : ∀ (i j : ℕ) (k : Fin 5), Φ (cv M1 i) k - Φ (cv M1 j) k = ((3 * (i : ℝ) + 1 / 2) ^ 2 - (3 * (j : ℝ) + 1 / 2) ^ 2) / 2 * Φ (em ![1, 0, 0]) k - ((3 * (i : ℝ) + 1 / 2) - (3 * (j : ℝ) + 1 / 2)) * Φ (em ![0, 1, 0]) k := by
    intro i j k
    have e := congrFun (congrArg Φ (cv_sub M1 i j)) k
    rw [map_sub, map_sub, map_smul, map_smul] at e
    exact e
  have eq : ∀ i ∈ (Finset.Icc 1 J).filter (fun j => Gd N1 M1 c X' (y j)), ∀ j ∈ (Finset.Icc 1 J).filter (fun j => Gd N1 M1 c X' (y j)), Φ (cv M1 i) 2 = Φ (cv M1 j) 2 := by
    intro i hi j hj
    obtain ⟨hi, gi⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, gj⟩ := Finset.mem_filter.1 hj
    have d3 := df i j 3
    have d4 := df i j 4
    rw [z3, z3] at d3
    rw [z4, z4] at d4
    rw [hy i hi, hy j hj] at d3 d4 ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at d3 d4 ⊢
    have q : gv N1 M1 c X' C' (.inr (y i)) 3 * gv N1 M1 c X' C' (.inr (y j)) 4 = gv N1 M1 c X' C' (.inr (y j)) 3 * gv N1 M1 c X' C' (.inr (y i)) 4 := by
      apply mul_left_cancel₀ (mul_ne_zero (hm i hi) (hm j hj))
      linear_combination (m j * gv N1 M1 c X' C' (.inr (y j)) 4) * d3 - (m j * gv N1 M1 c X' C' (.inr (y j)) 3) * d4
    obtain ⟨a, b⟩ := good_eq h' gi gj q
    rw [b] at d4
    have : m i = m j := by
      apply mul_right_cancel₀ (gv4_ne hA' (y j))
      linear_combination d4
    rw [a, this]
  obtain ⟨a, ha, b, hb, d, hd, e1, e2, e3⟩ := Finset.two_lt_card.1 cG
  exact tang (g := fun j => Φ (cv M1 j) 2) e1 e2 e3 (fun i j => df i j 2) (eq a ha b hb) (eq a ha d hd)

/-! ## 5. Equivalent models have the same columns -/
/-- TWO MODELS THAT ARE EQUIVALENT BY ANY BIJECTION HAVE THE SAME FURTHER COLUMNS -/
theorem same_X [Fintype ι] (hA : Sys0 N1 M1 X C) (hA' : Sys0 N1 M1 X' C') (h : X.card = c) (h' : X'.card = c) (hs : ∀ x ∈ X, 2 * x < (N1 : ℝ) + 100) (hs' : ∀ x ∈ X', 2 * x < (N1 : ℝ) + 100)
    (big : 3 * (9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) + 3) + 1000 ≤ N1) (hq : PU6.ProjEquiv (Qc N1 M1 c X C h) (Qc N1 M1 c X' C' h')) : X = X' := by
  obtain ⟨σ, hq⟩ := hq
  obtain ⟨Φ, l, Φi, hl, H⟩ := lin hA hA' h h' hq
  have hc := cols hA hA' h h' hl H (by omega)
  have hr := rest hc
  have cu := colu_c hA h
  have cu' := colu_c hA' h'
  choose τ hτ using hc
  have Hc : ∀ t, Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) = l (.inl t) • em (side (N1 + c + 100 + 1) (col N1 X') (τ t).val) := fun t => by
    have k := H (.inl t); rw [hτ] at k; exact k
  have zz : ∀ k : Fin 5, (∀ w, em w k = 0) → ∀ w, Φ (em w) k = 0 := by
    intro k hk w
    have : (LinearMap.proj k ∘ₗ Φ ∘ₗ em : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = 0 := by
      by_contra q
      have a := two cu _ q Finset.univ (fun t _ => by
        show Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) k = 0
        rw [Hc, Pi.smul_apply, hk, smul_zero])
      rw [Finset.card_univ, ZMod.card] at a
      omega
    exact congrFun (congrArg DFunLike.coe this) w
  have z3 := zz 3 (fun w => rfl)
  have z4 := zz 4 (fun w => rfl)
  obtain ⟨t0, t1⟩ := third (C := C) (X := X) hA' h' hl H (by omega) hr z3 z4
  -- the map in coordinates
  have ex : ∀ (a b d : ℝ) (k : Fin 5), Φ (em ![a, b, d]) k = a * Φ (em ![1, 0, 0]) k + b * Φ (em ![0, 1, 0]) k + d * Φ (em ![0, 0, 1]) k := by
    intro a b d k
    have : em ![a, b, d] = a • em ![1, 0, 0] + b • em ![0, 1, 0] + d • em ![0, 0, 1] := by ext i; fin_cases i <;> simp [em]
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]; rfl
  set κ := Φ (em ![0, 0, 1]) 2 with hκ
  have eqs : ∀ t : ZMod (N1 + c + 100 + 1), ep (N1 + c + 100 + 1) t.val * κ = l (.inl t) * ep (N1 + c + 100 + 1) (τ t).val ∧
      ep (N1 + c + 100 + 1) t.val * (pp (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![1, 0, 0]) 0 - qq (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![0, 1, 0]) 0 + Φ (em ![0, 0, 1]) 0) = l (.inl t) * (ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val) ∧
      ep (N1 + c + 100 + 1) t.val * (pp (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![1, 0, 0]) 1 - qq (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![0, 1, 0]) 1 + Φ (em ![0, 0, 1]) 1) = l (.inl t) * -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val) := by
    intro t
    have k := Hc t
    rw [side_eq, side_eq] at k
    have k0 := congrFun k 0; have k1 := congrFun k 1; have k2 := congrFun k 2
    rw [ex] at k0 k1 k2
    rw [t0, t1] at k2
    refine ⟨?_, ?_, ?_⟩
    · have : (l (.inl t) • em ![ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val, -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val), ep (N1 + c + 100 + 1) (τ t).val]) 2 = l (.inl t) * ep (N1 + c + 100 + 1) (τ t).val := rfl
      rw [this] at k2; linear_combination k2
    · have : (l (.inl t) • em ![ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val, -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val), ep (N1 + c + 100 + 1) (τ t).val]) 0 = l (.inl t) * (ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val) := rfl
      rw [this] at k0; linear_combination k0
    · have : (l (.inl t) • em ![ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val, -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val), ep (N1 + c + 100 + 1) (τ t).val]) 1 = l (.inl t) * -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val) := rfl
      rw [this] at k1; linear_combination k1
  have en : ∀ t, ep (N1 + c + 100 + 1) t ≠ 0 := fun t => by rcases ep_sq (N1 + c + 100 + 1) t with k | k <;> rw [k] <;> norm_num
  have κn : κ ≠ 0 := by
    intro q
    have k := (eqs 0).1
    rw [q, mul_zero] at k
    exact mul_ne_zero (hl _).ne' (en _) k.symm
  have vn : ∀ t : ℕ, t < (N1 + c + 100 + 1) → ((t : ℕ) : ZMod (N1 + c + 100 + 1)).val = t := fun t ht => ZMod.val_cast_of_lt ht
  refine plane cu cu' (by have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _; linarith) (h.trans h'.symm) hs hs' (by omega) (fun t => (τ (t : ZMod (N1 + c + 100 + 1))).val) (fun t _ => ZMod.val_lt _) ?_
    (A0 := Φ (em ![0, 0, 1]) 0 / κ) (A1 := Φ (em ![1, 0, 0]) 0 / κ) (A2 := -(Φ (em ![0, 1, 0]) 0 / κ)) (B0 := -(Φ (em ![0, 0, 1]) 1 / κ)) (B1 := -(Φ (em ![1, 0, 0]) 1 / κ)) (B2 := Φ (em ![0, 1, 0]) 1 / κ) ?_ ?_
  · intro a b ha hb e
    have e1 := ZMod.val_injective (N1 + c + 100 + 1) e
    have e2 : σ (.inl (a : ZMod (N1 + c + 100 + 1))) = σ (.inl (b : ZMod (N1 + c + 100 + 1))) := by rw [hτ, hτ, e1]
    have e3 := congrArg ZMod.val (Sum.inl_injective (σ.injective e2))
    rwa [vn a ha, vn b hb] at e3
  · rintro ⟨q0, q1⟩
    have r0 : Φ (em ![1, 0, 0]) 0 = 0 := (div_eq_zero_iff.1 q0).resolve_right κn
    have r1 : Φ (em ![1, 0, 0]) 1 = 0 := (div_eq_zero_iff.1 (neg_eq_zero.1 q1)).resolve_right κn
    have r : Φ (em ![1, 0, 0]) = 0 := by
      ext i; fin_cases i
      · exact r0
      · exact r1
      · exact t0
      · exact z3 _
      · exact z4 _
    have r' := Φi (r.trans (map_zero Φ).symm)
    have := congrFun r' 0
    simp [em] at this
  · intro t ht
    obtain ⟨k2, k0, k1⟩ := eqs (t : ZMod (N1 + c + 100 + 1))
    rw [vn t ht] at k0 k1 k2
    constructor
    · show pp (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val = _
      apply mul_left_cancel₀ (mul_ne_zero (en t) κn)
      field_simp
      linear_combination (pp (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val) * k2 - k0
    · show qq (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val = _
      apply mul_left_cancel₀ (mul_ne_zero (en t) κn)
      field_simp
      linear_combination (qq (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val) * k2 + k1

end

/-! ## 6. The end theorem -/
noncomputable instance (K : ℕ) : Fintype (Ic K) := Fintype.ofFinite _

/-- different systems have different further columns -/
theorem XS_ne (K : ℕ) {s s' : ℕ} (h : s < s') (h' : s' ≤ K) : XS (SS K) (frs s) ≠ XS (SS K) (frs s') := by
  intro e
  have m : vl (frs s) (2 * pj s + 1) ∈ XS (SS K) (frs s) := mem_XS.2 ⟨27 + 36 * s, mem_SS.2 ⟨s, by omega, by omega⟩, by unfold pj; push_cast; ring_nf⟩
  rw [e] at m
  obtain ⟨p, -, hp⟩ := mem_XS.1 m
  have x := congrArg xi hp
  rw [xi_vl (fr_ok s), xi_vl (fr_ok s')] at x
  rw [← x, V1, V1] at hp
  have b : tv s s = tv s' s := by linarith
  unfold tv at b
  rw [ite_eq_right (by omega), ite_eq_left (by omega)] at b
  norm_num at b

theorem XS_half (K N s : ℕ) (hN : 72 * K + 1000 ≤ N) : ∀ x ∈ XS (SS K) (frs s), 2 * x < ((36 * K + 100 + N : ℕ) : ℝ) + 100 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
  have a : p < 36 * K + 100 + 0 := SS_lt p hp
  have b := (fr_ok s p).2
  have a' : (p : ℝ) < 36 * K + 100 := by exact_mod_cast a
  have c : (72 * K + 1000 : ℝ) ≤ N := by exact_mod_cast hN
  rw [vl_odd]
  push_cast
  linarith

theorem proj_symm {V κ : Type} {v : V → Fin 4 → ℝ} {w : κ → Fin 4 → ℝ} (h : PU6.ProjEquiv v w) : PU6.ProjEquiv w v := by
  obtain ⟨σ, g, k, hk⟩ := h
  refine ⟨σ.symm, g.symm, fun i => (k (σ.symm i))⁻¹, fun i => ⟨inv_pos.2 (hk _).1, ?_⟩⟩
  have e := (hk (σ.symm i)).2
  rw [σ.apply_symm_apply] at e
  rw [LinearEquiv.symm_apply_eq, map_smul, e, smul_smul, inv_mul_cancel₀ (hk _).1.ne', one_smul]

theorem proj_trans {V κ μ : Type} {v : V → Fin 4 → ℝ} {w : κ → Fin 4 → ℝ} {z : μ → Fin 4 → ℝ} (h : PU6.ProjEquiv v w) (h' : PU6.ProjEquiv w z) : PU6.ProjEquiv v z := by
  obtain ⟨σ, g, k, hk⟩ := h
  obtain ⟨σ', g', k', hk'⟩ := h'
  refine ⟨σ.trans σ', g.trans g', fun i => k i * k' (σ i), fun i => ⟨mul_pos (hk i).1 (hk' _).1, ?_⟩⟩
  show g' (g ((1 : ℝ), v i)) = _
  rw [(hk i).2, map_smul, (hk' _).2, smul_smul]; rfl

/-- the models are not equivalent by any bijection -/
theorem QQ_nameless (K N : ℕ) (hN : 3 * (9 * (100 * K + 100 + 101) + Fintype.card (Ic K) + 5 * (4 * (SS K).card + 2) + 3) + 72 * K + 1000 ≤ N) {s s' : ℕ} (h : s ≠ s') (hs : s ≤ K) (hs' : s' ≤ K) :
    ¬ PU6.ProjEquiv (QQ K N s) (QQ K N s') := by
  intro q
  have e := same_X (sys K N s) (sys K N s') _ _ (XS_half K N s (by omega)) (XS_half K N s' (by omega)) (by omega) q
  rcases Nat.lt_or_gt_of_ne h with k | k
  · exact XS_ne K k hs' e
  · exact XS_ne K k hs e.symm

/-- FOR EACH k ≥ 1 AND EACH N: a 4-polytope with more than N vertices that has exactly k realizations up to projective equivalence, with the names of the vertices AND without the names -/
theorem k_classes_nameless (k : ℕ) (hk : 1 ≤ k) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (Q : Fin k → V → Fin 4 → ℝ), N < Fintype.card V ∧
    (∀ i, PU6.IsPolytope (Q i)) ∧ (∀ i j, PU6.IsCombIso (Q i) (Q j) (Equiv.refl V)) ∧ (∀ i j, i ≠ j → ¬ PU6.ProjEquiv (Q i) (Q j)) ∧
    (∀ (i : Fin k) (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ), PU6.IsPolytope w → ∀ σ : V ≃ κ, PU6.IsCombIso (Q i) w σ → ∃! j, PU6.IsProjIso (Q j) w σ) ∧
    ∀ (i : Fin k) (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ), PU6.IsPolytope w → PU6.CombEquiv (Q i) w → ∃! j, PU6.ProjEquiv (Q j) w := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N', hN, hN'⟩ : ∃ N', N ≤ N' ∧ 3 * (9 * (100 * K + 100 + 101) + Fintype.card (Ic K) + 5 * (4 * (SS K).card + 2) + 3) + 72 * K + 1000 ≤ N' := ⟨_, le_max_left _ _, le_max_right _ _⟩
  letI fV : Fintype (VV (Ic K) (36 * K + 100 + N') (100 * K + 100) (SS K).card) := Fintype.ofFinite _
  have ne : ∀ i j : Fin (K + 1), i ≠ j → ¬ PU6.ProjEquiv (QQ K N' i) (QQ K N' j) := fun i j h => QQ_nameless K N' hN' (fun e => h (Fin.ext e)) (by omega) (by omega)
  have real : ∀ (i : Fin (K + 1)) (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : VV (Ic K) (36 * K + 100 + N') (100 * K + 100) (SS K).card ≃ κ), PU6.IsCombIso (QQ K N' i) w σ → ∃ j : Fin (K + 1), PU6.IsProjIso (QQ K N' j) w σ :=
    fun i κ _ w σ hσ => by
      obtain ⟨s', h1, h2⟩ := QQ_real K N' (s := i) (by omega) w σ hσ
      exact ⟨⟨s', by omega⟩, h2⟩
  refine ⟨VV (Ic K) (36 * K + 100 + N') (100 * K + 100) (SS K).card, fV, fun i => QQ K N' i, ?_, fun i => QQ_poly K N' i, fun i j => QQ_comb K N' i j, ne, fun i κ _ w _ σ hσ => ?_, fun i κ _ w _ hw => ?_⟩
  · have c := Fintype.card_le_of_injective (Sum.inl : ZMod (36 * K + 100 + N' + (SS K).card + 100 + 1) → VV (Ic K) (36 * K + 100 + N') (100 * K + 100) (SS K).card) Sum.inl_injective
    rw [ZMod.card] at c
    exact lt_of_lt_of_le (by omega) c
  · obtain ⟨j, h2⟩ := real i κ w σ hσ
    refine ⟨j, h2, fun j' hj => ?_⟩
    by_contra q
    exact ne j' j q (proj_trans ⟨σ, hj⟩ (proj_symm ⟨σ, h2⟩))
  · obtain ⟨σ, hσ⟩ := hw
    obtain ⟨j, h2⟩ := real i κ w σ hσ
    refine ⟨j, ⟨σ, h2⟩, fun j' hj => ?_⟩
    by_contra q
    exact ne j' j q (proj_trans hj (proj_symm ⟨σ, h2⟩))

end PT4.Nls

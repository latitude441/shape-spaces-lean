/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.SmallClaims

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let F be a list of points in R^r, r <= D. The repeated pyramid F' over F has the points (F_i, 0) in R^D and the apexes e_(r+1), ..., e_D, the unit vectors of the new coordinates.
1. Faces. A set Z of names is a face of F' if and only if the names of F in Z are a face of F. For a form f on the pyramid restrict it to R^r. For a form g on R^r take the form g(1 - sum x_k, x_1..x_r) + sum m_k x_k, k > r, which is g on the base and m_k at the apex e_k, with m_k = 0 for the apexes in Z and m_k = 1 for the others.
2. So the pyramid of a polytope is a polytope: the vectors (1, F'_a) span, and each single name is a face. The faces of F' depend only on those of F. So for realizations F_j(y) of Phi_j the pyramids F'_j(y) are realizations of the pyramid Phi'_j. The coordinates of F'_j(y) are those of F_j(y), 0 and 1, so they are regular.
3. The construction uses only the coordinates of F_j(y) and the numbers r_j and D. So F_(hj)(hy) = F_j(y) gives F'_(hj)(hy) = F'_j(y), and Phi_(hj) = Phi_j gives Phi'_(hj) = Phi'_j.
4. F_j(y) is a face of F'_j(y). A face of a face of w is a face of w. So a marked face of w with the shape F'_j(y) contains the marked face with the shape F_j(y): leave out the names of the apexes.
5. Let the data of Theorem D be given. Use the theorem for the pyramids, D = d - 1, and leave out the apexes in the lists e_j. The lists stay disjoint, e_(hj) = s(h) e_j stays true, and by 4 they are marked faces with the shapes F_j. P, s, Theta and W do not change.
6. `pyr_up` (library, `Library/FacesAnyDim/`): the same construction for one family, one pyramid at a time. For D = r there is nothing to do. For the step from D to D+1 take the pyramid over the family with the apex at the new unit vector. By 1 the face lattice of the pyramid does not depend on y, and by 2 the coordinates are regular. By 4 the base of the pyramid is a marked face of it with the shape F(y).

=== FIDELITY
Printed (Section 3.2): "By repeated pyramids over the polytopes F_j(y) with the apexes at unit vectors in new coordinates we may assume that all Phi_j have dimension d-1: a face of a facet is a face, and the pyramids satisfy the hypotheses again."
Lean:
* "repeated pyramids ... with the apexes at unit vectors in new coordinates": `pyrs D F`; `pyrs_step` says that one more dimension is one more pyramid.
* "the pyramids satisfy the hypotheses again": `pyramids_again`. The pyramids are realizations of the pyramid over Phi_j, with regular coordinates, Phi'_(hj) = Phi'_j and F'_(hj)(hy) = F'_j(y) (the equation (1.2)), and the names of F_j are carried as before.
* "a face of a facet is a face": `face_of_marked_face` (for a marked face w with the shape Q the faces of Q are the faces of w in it) and `marked_face_of_pyramid`.
* "we may assume that all Phi_j have dimension d-1": `facets_suffice`. If the statement of Theorem D holds in the dimension d for all data with dim Phi_j = d-1, then it holds for all data with dim Phi_j < d. `FacetStatementD` is `StatementD` of Challenge.lean, word for word, with r_j + 1 = d in place of r_j < d.
* `pyr_up` of the library is the reduction for one family without a group: for each k there is a regular family F'(y) of realizations of one (r+k)-polytope and one list of names, the same for all y, that is a marked face of F'(y) with the shape F(y). It does not say where the apexes are; `pyramids_again` does.
"Theorem D" is the theorem of Section 1 of the print with the conditions (1.1) and (1.2).
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `pyrs_step` SAME. `pyramids_again` SAME. `face_of_marked_face` STRONGER: for marked faces of each dimension, and in both directions. `marked_face_of_pyramid` SAME. `facets_suffice` SAME: an implication between two statements, as the printed
reduction is; it does not prove Theorem D.
-/

namespace NamelessShapes.Remarks

/-- The repeated pyramid in `ℝ^D` over the points `F i` of `ℝ^r`: the points `(F i, 0)`, and the unit vectors of the new coordinates `r + 1, …, D` as apexes. -/
def pyrs {I : Type} {r : ℕ} (D : ℕ) (F : I → Fin r → ℝ) : I ⊕ Fin (D - r) → Fin D → ℝ
  | .inl i, a => if h : a.1 < r then F i ⟨a.1, h⟩ else 0
  | .inr k, a => if a.1 = r + k.1 then 1 else 0

section
open PT4.G
open PU6 (IsPolytope IsFace IsCombIso)

variable {I : Type} {r D : ℕ}

/-- `(t, x) ↦ (t, x, 0)` -/
def upD (r D : ℕ) : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin D → ℝ)) where
  toFun z := (z.1, fun a => if h : a.1 < r then z.2 ⟨a.1, h⟩ else 0)
  map_add' z z' := Prod.ext rfl (funext fun a => by by_cases h : a.1 < r <;> simp [h])
  map_smul' t z := Prod.ext rfl (funext fun a => by by_cases h : a.1 < r <;> simp [h])

/-- the new coordinate number `k` -/
def newc (h : r ≤ D) (k : Fin (D - r)) : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] ℝ := LinearMap.proj (⟨r + k.1, by omega⟩ : Fin D) ∘ₗ LinearMap.snd ℝ ℝ (Fin D → ℝ)

/-- the projection from the apexes: `(t, x) ↦ (t - ∑ x_k, x₁, …, x_r)`, the sum over the new coordinates -/
def dn (h : r ≤ D) : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] (ℝ × (Fin r → ℝ)) :=
  LinearMap.prod (LinearMap.fst ℝ ℝ (Fin D → ℝ) - ∑ k, newc h k) (LinearMap.pi fun a : Fin r => LinearMap.proj (⟨a.1, by omega⟩ : Fin D) ∘ₗ LinearMap.snd ℝ ℝ (Fin D → ℝ))

theorem newc_apply (h : r ≤ D) (k : Fin (D - r)) (z : ℝ × (Fin D → ℝ)) : newc h k z = z.2 ⟨r + k.1, by omega⟩ := rfl

theorem dn_apply (h : r ≤ D) (z : ℝ × (Fin D → ℝ)) : dn h z = (z.1 - ∑ k, newc h k z, fun a : Fin r => z.2 ⟨a.1, by omega⟩) := by
  refine Prod.ext ?_ rfl
  show (LinearMap.fst ℝ ℝ (Fin D → ℝ) - ∑ k, newc h k) z = _
  rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl

theorem up_base (F : I → Fin r → ℝ) (i : I) : upD r D (1, F i) = (1, pyrs D F (.inl i)) := rfl

theorem newc_base (h : r ≤ D) (F : I → Fin r → ℝ) (k : Fin (D - r)) (i : I) : newc h k (1, pyrs D F (.inl i)) = 0 := by
  rw [newc_apply]; show (if h : r + k.1 < r then _ else _) = (0 : ℝ); rw [dite_eq_right (by omega)]

theorem newc_apex (h : r ≤ D) (F : I → Fin r → ℝ) (k l : Fin (D - r)) : newc h k (1, pyrs D F (.inr l)) = if k = l then 1 else 0 := by
  rw [newc_apply]; show (if r + k.1 = r + l.1 then (1 : ℝ) else 0) = _
  by_cases q : k = l
  · simp [q]
  · have : k.1 ≠ l.1 := fun e => q (Fin.ext e)
    simp [q, this]

theorem dn_base (h : r ≤ D) (F : I → Fin r → ℝ) (i : I) : dn h (1, pyrs D F (.inl i)) = (1, F i) := by
  rw [dn_apply]; simp only [newc_base, Finset.sum_const_zero, sub_zero]
  exact Prod.ext rfl (funext fun a => dite_eq_left a.2)

theorem dn_apex (h : r ≤ D) (F : I → Fin r → ℝ) (l : Fin (D - r)) : dn h (1, pyrs D F (.inr l)) = 0 := by
  rw [dn_apply]; simp only [newc_apex, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  exact Prod.ext rfl (funext fun a => ite_eq_right (show ¬ a.1 = r + l.1 by omega))

theorem split_up (h : r ≤ D) (F : I → Fin r → ℝ) (z : ℝ × (Fin D → ℝ)) : z = upD r D (dn h z) + ∑ k, newc h k z • ((1, pyrs D F (.inr k)) : ℝ × (Fin D → ℝ)) := by
  rw [dn_apply]
  refine Prod.ext ?_ (funext fun a => ?_)
  · rw [Prod.fst_add, Prod.fst_sum]; simp [upD]
  · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    show z.2 a = (if q : a.1 < r then z.2 ⟨a.1, _⟩ else 0) + ∑ k : Fin (D - r), newc h k z * (if a.1 = r + k.1 then 1 else 0)
    by_cases q : a.1 < r
    · rw [dite_eq_left q, Finset.sum_eq_zero, add_zero]
      intro k _; rw [ite_eq_right (by omega), mul_zero]
    · rw [dite_eq_right q, zero_add, Finset.sum_eq_single ⟨a.1 - r, by omega⟩]
      · rw [ite_eq_left (show a.1 = r + (a.1 - r) by omega), mul_one, newc_apply]
        exact congrArg z.2 (Fin.ext (show a.1 = r + (a.1 - r) by omega))
      · intro k _ hk
        rw [ite_eq_right, mul_zero]
        intro e; exact hk (Fin.ext (show k.1 = a.1 - r by omega))
      · intro k; exact absurd (Finset.mem_univ _) k

/-- the faces of the repeated pyramid -/
theorem faces_pyrs (h : r ≤ D) (F : I → Fin r → ℝ) (Z : Set (I ⊕ Fin (D - r))) : IsFace (pyrs D F) Z ↔ IsFace F (Sum.inl ⁻¹' Z) := by
  classical
  constructor
  · intro hZ
    obtain ⟨f, f1, f2⟩ := (face_iff _ _).1 hZ
    refine (face_iff _ _).2 ⟨f ∘ₗ upD r D, fun i => f1 (.inl i), ?_⟩
    rw [f2]; rfl
  · intro hZ
    obtain ⟨g, g1, g2⟩ := (face_iff _ _).1 hZ
    let m : Fin (D - r) → ℝ := fun k => if (Sum.inr k : I ⊕ Fin (D - r)) ∈ Z then 0 else 1
    let f : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] ℝ := g ∘ₗ dn h + ∑ k, m k • newc h k
    have fv : ∀ z, f z = g (dn h z) + ∑ k, m k * newc h k z := fun z => by
      show (g ∘ₗ dn h + ∑ k, m k • newc h k) z = _
      rw [LinearMap.add_apply, LinearMap.sum_apply]; rfl
    have b1 : ∀ i, f (1, pyrs D F (.inl i)) = g (1, F i) := fun i => by
      rw [fv, dn_base]; simp only [newc_base, mul_zero, Finset.sum_const_zero, add_zero]
    have b2 : ∀ k, f (1, pyrs D F (.inr k)) = m k := fun k => by
      rw [fv, dn_apex, map_zero, zero_add]; simp only [newc_apex, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine (face_iff _ _).2 ⟨f, ?_, ?_⟩
    · rintro (i | k)
      · rw [b1]; exact g1 i
      · rw [b2]; show 0 ≤ if _ then (0 : ℝ) else 1; split_ifs <;> norm_num
    · ext x; rcases x with i | k
      · show _ ↔ f _ = 0
        rw [b1]
        have : i ∈ Sum.inl ⁻¹' Z ↔ g (1, F i) = 0 := by rw [g2]; rfl
        exact this
      · show _ ↔ f _ = 0
        rw [b2]; show _ ↔ (if _ then (0 : ℝ) else 1) = 0
        split_ifs with q <;> simp [q]

theorem poly_pyrs [Finite I] (h : r ≤ D) {F : I → Fin r → ℝ} (hF : IsPolytope F) : IsPolytope (pyrs D F) := by
  have := Fintype.ofFinite I
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ ?_⟩
  · have hs := PT4Fin.span_of_affine F hF.1
    set W := Submodule.span ℝ (Set.range fun x => ((1, pyrs D F x) : ℝ × (Fin D → ℝ))) with hW
    have a : ∀ z, upD r D z ∈ W := fun z => by
      have h1 : upD r D z ∈ Submodule.map (upD r D) (Submodule.span ℝ (Set.range fun i => ((1, F i) : ℝ × (Fin r → ℝ)))) := by rw [hs]; exact ⟨z, trivial, rfl⟩
      rw [Submodule.map_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨.inl i, rfl⟩
    rw [eq_top_iff]
    intro z _
    rw [split_up h F z]
    exact W.add_mem (a _) (W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨.inr k, rfl⟩))
  · rintro (i | k)
    · refine (faces_pyrs h F _).2 ?_
      have : (Sum.inl ⁻¹' ({Sum.inl i} : Set (I ⊕ Fin (D - r))) : Set I) = {i} := by ext; simp
      rw [this]; exact PT4Fin.face_vertex F hF.2 i
    · refine (faces_pyrs h F _).2 ?_
      have : (Sum.inl ⁻¹' ({Sum.inr k} : Set (I ⊕ Fin (D - r))) : Set I) = ∅ := by ext; simp
      rw [this]; exact PT4Fin.face_empty F

theorem faceAs_pyrs (h : r ≤ D) (F : I → Fin r → ℝ) : FaceAs F (pyrs D F) (Sum.inl : I → I ⊕ Fin (D - r)) := by
  refine ⟨Sum.inl_injective, (faces_pyrs h F _).2 ((face_iff _ _).2 ⟨0, fun _ => le_rfl, by ext; simp⟩), upD r D, fun _ => 1, fun z z' e => ?_, fun i => ⟨one_pos, by rw [one_smul, up_base]⟩⟩
  have h1 : z.1 = z'.1 := congrArg (fun p : ℝ × (Fin D → ℝ) => p.1) e
  refine Prod.ext h1 (funext fun a => ?_)
  have h2 : (if q : a.1 < r then z.2 ⟨a.1, q⟩ else 0) = if q : a.1 < r then z'.2 ⟨a.1, q⟩ else 0 := congrArg (fun p : ℝ × (Fin D → ℝ) => p.2 ⟨a.1, by omega⟩) e
  rwa [dite_eq_left a.2, dite_eq_left a.2] at h2

theorem comb_pyrs (h : r ≤ D) {F G : I → Fin r → ℝ} (k : IsCombIso F G (Equiv.refl I)) : IsCombIso (pyrs D F) (pyrs D G) (Equiv.refl _) := fun Z => by
  rw [faces_pyrs h, k]; simp [faces_pyrs h]

/-- One more dimension is one more pyramid: up to a bijection of the names, `pyrs (D + 1) F` is the pyramid over `pyrs D F` with the apex `(0, …, 0, 1)`; and `pyrs r F` is `F`. -/
theorem pyrs_step (h : r ≤ D) (F : I → Fin r → ℝ) : (∃ σ : Option (I ⊕ Fin (D - r)) ≃ I ⊕ Fin (D + 1 - r), ∀ x, pyrs (D + 1) F (σ x) = pyr (pyrs D F) x) ∧
    ∃ σ : I ≃ I ⊕ Fin (r - r), ∀ i, pyrs r F (σ i) = F i := by
  constructor
  · refine ⟨{ toFun := fun x => match x with
                | none => .inr ⟨D - r, by omega⟩
                | some (.inl i) => .inl i
                | some (.inr k) => .inr ⟨k.1, by omega⟩
              invFun := fun x => match x with
                | .inl i => some (.inl i)
                | .inr k => if h : k.1 < D - r then some (.inr ⟨k.1, h⟩) else none
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · rintro (_ | i | k)
      · simp
      · rfl
      · simp
    · rintro (i | k)
      · rfl
      · by_cases q : k.1 < D - r
        · simp [q]
        · have : k.1 = D - r := by omega
          simp only [dite_eq_right q]; exact congrArg Sum.inr (Fin.ext this.symm)
    · rintro (_ | i | k) <;> funext a <;> refine Fin.lastCases ?_ (fun a => ?_) a
      · show (if D = r + (D - r) then (1 : ℝ) else 0) = _
        rw [ite_eq_left (by omega)]; simp [pyr]
      · show (if a.1 = r + (D - r) then (1 : ℝ) else 0) = _
        rw [ite_eq_right (by omega)]; simp [pyr]
      · show (if q : D < r then _ else (0 : ℝ)) = _
        rw [dite_eq_right (by omega)]; simp [pyr]
      · simp [pyr, pyrs]
      · show (if D = r + k.1 then (1 : ℝ) else 0) = _
        rw [ite_eq_right (by omega)]; simp [pyr]
      · simp [pyr, pyrs]
  · have : IsEmpty (Fin (r - r)) := by rw [Nat.sub_self]; infer_instance
    exact ⟨(Equiv.sumEmpty I _).symm, fun i => funext fun a => dite_eq_left a.2⟩

end

theorem cast_inl {A B : Type} {m n : ℕ} (q : A = B) (q' : m = n) (p : (A ⊕ Fin m) = (B ⊕ Fin n)) (i : A) : cast p (.inl i) = .inl (cast q i) := by
  subst q; subst q'; rfl

theorem pyrs_cast {A B : Type} {m n D : ℕ} (q : A = B) (q' : m = n) (p : (A ⊕ Fin (D - m)) = (B ⊕ Fin (D - n))) {f : A → Fin m → ℝ} {f' : B → Fin n → ℝ}
    (h : ∀ i a, f i a = f' (cast q i) (Fin.cast q' a)) (x : A ⊕ Fin (D - m)) : pyrs D f x = pyrs D f' (cast p x) := by
  subst q; subst q'
  have : f = f' := funext fun i => funext fun a => h i a
  subst this; rfl

open NamelessShapes.Challenge

/-- **A face of a facet is a face.** Let `e` be a marked face of `w` with the shape `Q`. A set `Z` of names of `Q` is a face of `Q` if and only if its image is a face of `w`. -/
theorem face_of_marked_face {I V : Type} [Finite V] {r d : ℕ} {Q : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : IsMarkedFace Q w e) (Z : Set I) : IsFace Q Z ↔ IsFace w (e '' Z) :=
  PT4.G.face_of_face h Z

/-- A marked face of `w` with the shape of the repeated pyramid over `F` contains a marked face with the shape `F`: leave out the names of the apexes. -/
theorem marked_face_of_pyramid {I V : Type} [Finite V] {r D d : ℕ} (h : r ≤ D) {F : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I ⊕ Fin (D - r) → V} (k : IsMarkedFace (pyrs D F) w e) :
    IsMarkedFace F w fun i => e (.inl i) :=
  PT4.Fd.FaceAs.trans (ε := Sum.inl) (e := e) (faceAs_pyrs h F) k

/-- **The pyramids satisfy the hypotheses again.** Let `F j y` be realizations of polytopes `φ j` of dimensions `r j ≤ D`, with coordinates that are regular on `S`, with `φ_{hj} = φ_j` and `F_{hj}(hy) = F_j(y)`.
Then the repeated pyramids in `ℝ^D` have the same properties: `pyrs D (φ j)` is a `D`-polytope, `F' j y = pyrs D (F j y)` is a realization of it with regular coordinates, and the two equations hold again (`eI'` moves the
names; on the names of `φ j` it is `eI`). -/
theorem pyramids_again {G : Type} [Group G] {ν : Type} {S : Set (ν → ℝ)} [MulAction G S] {J : Type} [MulAction G J] {I : J → Type} [∀ j, Finite (I j)] {r : J → ℕ} {φ : ∀ j, I j → Fin (r j) → ℝ} {D : ℕ}
    (hr : ∀ j, r j ≤ D) (hφ : ∀ j, IsPolytope (φ j)) (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j) (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) :
    (∀ j, IsPolytope (pyrs D (φ j))) ∧ ∃ F' : ∀ j, S → Realization (pyrs D (φ j)), (∀ j y, (F' j y).1 = pyrs D (F j y).1) ∧ (∀ j i a, Challenge.IsRegular fun y : S => (F' j y).1 i a) ∧
      ∃ eI' : ∀ (h : G) (j : J), (I (h • j) ⊕ Fin (D - r (h • j))) = (I j ⊕ Fin (D - r j)), (∀ h j i, cast (eI' h j) (.inl i) = .inl (cast (eI h j) i)) ∧
        (∀ h j i, pyrs D (φ (h • j)) i = pyrs D (φ j) (cast (eI' h j) i)) ∧ ∀ h j y i, (F' (h • j) (h • y)).1 i = (F' j y).1 (cast (eI' h j) i) := by
  have eI' : ∀ (h : G) (j : J), (I (h • j) ⊕ Fin (D - r (h • j))) = (I j ⊕ Fin (D - r j)) := fun h j => by rw [eI, er]
  refine ⟨fun j => poly_pyrs (hr j) (hφ j), fun j y => ⟨pyrs D (F j y).1, poly_pyrs (hr j) (F j y).2.1, comb_pyrs (hr j) (F j y).2.2⟩, fun _ _ => rfl, fun j i a => ?_, eI', fun h j i => ?_, fun h j i => ?_, fun h j y i => ?_⟩
  · have c : ∀ q : ℚ, Challenge.IsRegular fun _ : S => (q : ℝ) := fun q => ⟨MvPolynomial.C q, 1, fun y => by simp⟩
    rcases i with i | k
    · by_cases q : a.1 < r j
      · have : (fun y : S => pyrs D (F j y).1 (.inl i) a) = fun y : S => (F j y).1 i ⟨a.1, q⟩ := funext fun y => dite_eq_left q
        show Challenge.IsRegular fun y : S => pyrs D (F j y).1 (.inl i) a
        rw [this]; exact hF _ _ _
      · have : (fun y : S => pyrs D (F j y).1 (.inl i) a) = fun _ : S => ((0 : ℚ) : ℝ) := funext fun y => (dite_eq_right q).trans (by simp)
        show Challenge.IsRegular fun y : S => pyrs D (F j y).1 (.inl i) a
        rw [this]; exact c 0
    · have : (fun y : S => pyrs D (F j y).1 (.inr k) a) = fun _ : S => ((if a.1 = r j + k.1 then 1 else 0 : ℚ) : ℝ) := funext fun y => by
        show (if a.1 = r j + k.1 then (1 : ℝ) else 0) = _
        split_ifs <;> simp
      show Challenge.IsRegular fun y : S => pyrs D (F j y).1 (.inr k) a
      rw [this]; exact c _
  · exact cast_inl _ (by rw [er]) _ _
  · exact pyrs_cast (eI h j) (er h j) _ (eφ h j) i
  · exact pyrs_cast (eI h j) (er h j) _ (eF h j y) i

/-- `StatementD d condition`, word for word, with `r j + 1 = d` in place of `r j < d`: all marked faces have the dimension `d - 1`. -/
def FacetStatementD (d : ℕ) (condition : Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S →
  (condition → ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j + 1 = d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
    (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
    ∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)

/-- **Section 3.2: we may assume that all `Φ_j` have dimension `d - 1`.** If the statement of Theorem D holds in the dimension `d` for all data with `dim Φ_j = d - 1`, then it holds for all data with `dim Φ_j < d`.
This is so with the condition (1.1) and without it. -/
theorem facets_suffice (d : ℕ) (condition : Prop) (H : FacetStatementD d condition) : StatementD d condition := by
  intro G _ _ ρ hρ ν _ S _ hS hn hb cond J _ _ free I _ r φ hr hφ F hF eI er eφ eF N
  have hr' : ∀ j, r j ≤ d - 1 := fun j => by have := hr j; omega
  obtain ⟨p, F', f1, f2, eI', c, p1, p2⟩ := pyramids_again hr' hφ F hF eI er eφ eF
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, h6⟩ := H G ρ hρ ν S hS hn hb cond J free (fun j => I j ⊕ Fin (d - 1 - r j)) (fun _ => d - 1) (fun j => pyrs (d - 1) (φ j)) (fun j => by have := hr j; omega) p
    F' f2 eI' (fun _ _ => rfl) (fun h j i a => congrFun (p1 h j i) a) (fun h j y i a => congrFun (p2 h j y i) a) N
  refine ⟨V, fV, v, s, Θ, W, fun j i => e j (.inl i), h1, h2, h3, fun i j k => ?_, fun h j i => ?_, fun w j => ?_⟩
  · exact Set.disjoint_of_subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) (h4 i j k)
  · refine (h5 h j (.inl i)).trans ?_
    rw [c]
  · have := h6 w j
    rw [f1] at this
    exact marked_face_of_pyramid (hr' j) this

end NamelessShapes.Remarks

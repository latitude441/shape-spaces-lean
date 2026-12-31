/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Algebraic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: number field

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix

namespace PL.N1

/-- the finite list of the entries, all algebraic, lies in a real number field -/
theorem number_field {N : Type} [Finite N] (y : N → ℝ) (h : ∀ i, IsAlgebraic ℚ (y i)) : ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ ∀ i, y i ∈ K := by
  refine ⟨IntermediateField.adjoin ℚ (Set.range y), ?_, fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  exact IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (h i).isIntegral)

/-- a positive definite matrix has a symmetric square root that commutes with all matrices that commute with it -/
theorem root_ex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) : ∃ B : Matrix (Fin d) (Fin d) ℝ, Bᵀ = B ∧ B * B = A ∧ ∀ M : Matrix (Fin d) (Fin d) ℝ, M * A = A * M → M * B = B * M := by
  classical
  have hs := hA.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := hs.eigenvectorUnitary
  let D : Fin d → ℝ := hs.eigenvalues
  have UU : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff (A := U)).1 hs.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have UU' : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff' (A := U)).1 hs.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have sp : A = U * diagonal D * Uᵀ := by
    have := hs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this.trans (by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; rfl)
  -- a polynomial with p(λ) = sqrt λ at the eigenvalues
  let p : Polynomial ℝ := Lagrange.interpolate (Finset.univ.image D) id fun x => Real.sqrt x
  have pv : ∀ i, p.eval (D i) = Real.sqrt (D i) := fun i => Lagrange.eval_interpolate_at_node (fun x => Real.sqrt x) (v := id) Function.injective_id.injOn (Finset.mem_image_of_mem D (Finset.mem_univ i))
  let B : Matrix (Fin d) (Fin d) ℝ := Polynomial.aeval A p
  have cj : ∀ q : Polynomial ℝ, Polynomial.aeval A q = U * diagonal (fun i => q.eval (D i)) * Uᵀ := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, ← add_mul, ← mul_add, diagonal_add]; simp
    | monomial n a =>
      have pw : ∀ n : ℕ, A ^ n = U * diagonal (fun i => D i ^ n) * Uᵀ := fun n => by
        induction n with
        | zero => simp [UU]
        | succ n ih =>
          rw [pow_succ, ih]
          refine (congrArg (fun Z => U * diagonal (fun i => D i ^ n) * Uᵀ * Z) sp).trans ?_
          show U * diagonal (fun i => D i ^ n) * Uᵀ * (U * diagonal D * Uᵀ) = _
          calc U * diagonal (fun i => D i ^ n) * Uᵀ * (U * diagonal D * Uᵀ) = U * (diagonal (fun i => D i ^ n) * (Uᵀ * U) * diagonal D) * Uᵀ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [UU', Matrix.mul_one, diagonal_mul_diagonal]; simp only [pow_succ]
      rw [Polynomial.aeval_monomial, pw]
      have : diagonal (fun i => (Polynomial.monomial n a).eval (D i)) = a • diagonal (fun i => D i ^ n) := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp
  have Bf : B = U * diagonal (fun i => Real.sqrt (D i)) * Uᵀ := by rw [show B = _ from cj p]; simp only [pv]
  refine ⟨B, ?_, ?_, fun M hM => ?_⟩
  · rw [Bf]; simp [Matrix.mul_assoc]
  · rw [Bf]
    calc U * diagonal (fun i => Real.sqrt (D i)) * Uᵀ * (U * diagonal (fun i => Real.sqrt (D i)) * Uᵀ) = U * (diagonal (fun i => Real.sqrt (D i)) * (Uᵀ * U) * diagonal fun i => Real.sqrt (D i)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = A := by
        rw [UU', Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun i => Real.sqrt (D i) * Real.sqrt (D i)) = D := funext fun i => Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
        rw [this, ← sp]
  · show M * Polynomial.aeval A p = Polynomial.aeval A p * M
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
    | monomial n a =>
      have : M * A ^ n = A ^ n * M := (show Commute M A from hM).pow_right n
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc, this]

/-- the homomorphism of a finite group into O(d) with algebraic entries near a given one, and the intertwiner -/
theorem orth_alg {G : Type} [Group G] [Finite G] {d : ℕ} (M : G → Matrix (Fin d) (Fin d) ℝ) (M1 : M 1 = 1) (Mm : ∀ g h, M (g * h) = M g * M h) (Mo : ∀ g, (M g)ᵀ * M g = 1) :
    ∃ (Y : G → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ), (∀ g i j, IsAlgebraic ℚ (Y g i j)) ∧ P.det ≠ 0 ∧ (∀ g, Y g * P = P * M g) ∧ ∀ g, (Y g)ᵀ * Y g = 1 := by
  classical
  have := Fintype.ofFinite G
  let N : Type := G × Fin d × Fin d
  let mt : (N → ℝ) → G → Matrix (Fin d) (Fin d) ℝ := fun x g i j => x (g, i, j)
  let PP : (N → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => ∑ g : G, mt x g * M g⁻¹
  let x : N → ℝ := fun n => M n.1 n.2.1 n.2.2
  let S : Finset (MvPolynomial N ℤ) := (Finset.univ.image fun p : (G × G) × Fin d × Fin d =>
    ∑ k, MvPolynomial.X (p.1.1, p.2.1, k) * MvPolynomial.X (p.1.2, k, p.2.2) - MvPolynomial.X (p.1.1 * p.1.2, p.2.1, p.2.2)) ∪
    Finset.univ.image fun p : G × Fin d × Fin d => ∑ k, MvPolynomial.X (p.1, k, p.2.1) * MvPolynomial.X (p.1, k, p.2.2) - if p.2.1 = p.2.2 then 1 else 0
  have eS : ∀ (y : N → ℝ) (p : (G × G) × Fin d × Fin d), PT4.Face.ev y (∑ k, MvPolynomial.X (p.1.1, p.2.1, k) * MvPolynomial.X (p.1.2, k, p.2.2) - MvPolynomial.X (p.1.1 * p.1.2, p.2.1, p.2.2)) =
      (mt y p.1.1 * mt y p.1.2) p.2.1 p.2.2 - mt y (p.1.1 * p.1.2) p.2.1 p.2.2 := fun y p => by
    simp only [PT4.Face.ev, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Matrix.mul_apply]; rfl
  have eO : ∀ (y : N → ℝ) (p : G × Fin d × Fin d), PT4.Face.ev y (∑ k, MvPolynomial.X (p.1, k, p.2.1) * MvPolynomial.X (p.1, k, p.2.2) - if p.2.1 = p.2.2 then 1 else 0) =
      ((mt y p.1)ᵀ * mt y p.1) p.2.1 p.2.2 - (1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.2 := fun y p => by
    rw [Matrix.one_apply]
    split_ifs <;> simp only [PT4.Face.ev, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Matrix.mul_apply, MvPolynomial.eval₂_one, MvPolynomial.eval₂_zero] <;> rfl
  have Pc : Continuous PP := continuous_finsetSum _ fun g _ => (continuous_matrix fun i j => continuous_apply ((g, i, j) : N)).matrix_mul continuous_const
  have Px : PP x = (Fintype.card G : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    show ∑ g : G, M g * M g⁻¹ = _
    simp only [← Mm, mul_inv_cancel, M1, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  obtain ⟨y, ya, yU, yS⟩ := PT4.Syd.near_alg x S (fun P hP => by
      rcases Finset.mem_union.1 hP with hP | hP <;> obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hP
      · rw [eS]; show (M _ * M _) _ _ - M (_ * _) _ _ = 0; rw [Mm, sub_self]
      · rw [eO]; show ((M _)ᵀ * M _) _ _ - (1 : Matrix (Fin d) (Fin d) ℝ) _ _ = 0; rw [Mo, sub_self]) (U := {y | (PP y).det ≠ 0}) (isOpen_ne_fun Pc.matrix_det continuous_const) (by
      show (PP x).det ≠ 0
      rw [Px, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero))
  refine ⟨mt y, PP y, fun g i j => ya _, yU, fun h => ?_, fun g => ?_⟩
  · have ym : ∀ g h, mt y g * mt y h = mt y (g * h) := fun g h => by
      ext i j
      have := yS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((g, h), i, j))))
      rw [eS] at this; exact sub_eq_zero.1 this
    show mt y h * ∑ g, mt y g * M g⁻¹ = (∑ g, mt y g * M g⁻¹) * M h
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    show _ = mt y (h * g) * M (h * g)⁻¹ * M h
    rw [← Matrix.mul_assoc, ym, Matrix.mul_assoc _ (M _) (M h), ← Mm, _root_.mul_inv_rev, inv_mul_cancel_right]
  · ext i j
    have := yS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g, i, j))))
    rw [eO] at this; exact sub_eq_zero.1 this

/--
SOURCE. for a finite group G ⊂ O(d) there are c in O(d) and a real number field K such that all matrices c g c⁻¹, g in G, have entries in K.
HAND PROOF. The homomorphisms G → O(d) near the inclusion form the real points of an algebraic set over Q near one point, so by the density of the real algebraic points there is a homomorphism Y : G → O(d) with algebraic entries as near to the inclusion M as we like. P = Σ_g Y(g) M(g⁻¹) is near |G|·1, so det P ≠ 0, and Y(g)P = P M(g) (`orth_alg`). Then PᵀP commutes with all M(g), since M and Y are orthogonal. Let B be the symmetric square root of PᵀP; it is a polynomial in PᵀP, so it commutes with all M(g) (`root_ex`). Then c = P B⁻¹ is orthogonal and c M(g) c⁻¹ = P M(g) P⁻¹ = Y(g). The finitely many algebraic entries of the Y(g) generate a number field K (`number_field`). The proof uses the matrix P in the place of the characters of the text; the rest is the same.
FIDELITY. G is a finite subgroup of the matrix group `orthogonalGroup (Fin d) ℝ`, c is an element of this group. A real number field is an intermediate field K of ℝ over ℚ with `FiniteDimensional ℚ K`. No hypothesis on d. -/
theorem lem_field (d : ℕ) (G : Subgroup (orthogonalGroup (Fin d) ℝ)) [Finite G] :
    ∃ (c : orthogonalGroup (Fin d) ℝ) (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K ∧ ∀ g ∈ G, ∀ i j, (c * g * c⁻¹ : orthogonalGroup (Fin d) ℝ).1 i j ∈ K := by
  classical
  have oI : ∀ {A : Matrix (Fin d) (Fin d) ℝ}, A ∈ orthogonalGroup (Fin d) ℝ ↔ Aᵀ * A = 1 := fun {A} => by
    rw [orthogonalGroup, mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  let M : G → Matrix (Fin d) (Fin d) ℝ := fun g => g.1.1
  obtain ⟨Y, P, Ya, Pd, YP, Yo⟩ := orth_alg M rfl (fun _ _ => rfl) fun g => oI.1 g.1.2
  have Pu : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 Pd)
  have hpos : (Pᵀ * P).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self P
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨B, Bt, BB, Bc⟩ := root_ex _ hpos
  -- PᵀP commutes with the group
  have cm : ∀ g, M g * (Pᵀ * P) = (Pᵀ * P) * M g := fun g => by
    have h1 : (M g)ᵀ * (Pᵀ * P) * M g = Pᵀ * P := by
      calc (M g)ᵀ * (Pᵀ * P) * M g = (P * M g)ᵀ * (P * M g) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Pᵀ * ((Y g)ᵀ * Y g) * P := by rw [← YP, transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Yo, Matrix.mul_one]
    have h2 : M g * (M g)ᵀ = 1 := mul_eq_one_comm.1 (oI.1 g.1.2)
    calc M g * (Pᵀ * P) = M g * ((M g)ᵀ * (Pᵀ * P) * M g) := by rw [h1]
      _ = (M g * (M g)ᵀ) * (Pᵀ * P) * M g := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul]
  have Bd : B.det ≠ 0 := fun h => by
    have := congrArg det BB
    rw [det_mul, h, zero_mul, det_mul, det_transpose] at this
    exact mul_ne_zero Pd Pd this.symm
  have Bi : B * B⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 Bd)
  have Bi' : B⁻¹ * B = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 Bd)
  let c : Matrix (Fin d) (Fin d) ℝ := P * B⁻¹
  have co : cᵀ * c = 1 := by
    calc (P * B⁻¹)ᵀ * (P * B⁻¹) = B⁻¹ * (Pᵀ * P) * B⁻¹ := by rw [transpose_mul, transpose_nonsing_inv, Bt]; simp only [Matrix.mul_assoc]
      _ = (B⁻¹ * B) * (B * B⁻¹) := by rw [← BB]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Bi, Bi', Matrix.one_mul]
  have cY : ∀ g, c * M g = Y g * c := fun g => by
    have h1 : B⁻¹ * M g = M g * B⁻¹ := by
      calc B⁻¹ * M g = B⁻¹ * (M g * B) * B⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Bi, Matrix.mul_one]
        _ = (B⁻¹ * B) * M g * B⁻¹ := by rw [Bc _ (cm g)]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Bi', Matrix.one_mul]
    show P * B⁻¹ * M g = Y g * (P * B⁻¹)
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← YP, Matrix.mul_assoc]
  obtain ⟨K, K1, K2⟩ := number_field (fun p : G × Fin d × Fin d => Y p.1 p.2.1 p.2.2) fun p => Ya _ _ _
  refine ⟨⟨c, oI.2 co⟩, K, K1, fun g hg i j => ?_⟩
  have : ((⟨c, oI.2 co⟩ : orthogonalGroup (Fin d) ℝ) * g * (⟨c, oI.2 co⟩ : orthogonalGroup (Fin d) ℝ)⁻¹).1 = Y ⟨g, hg⟩ := by
    show c * g.1 * star c = _
    rw [cY ⟨g, hg⟩, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, mul_eq_one_comm.1 co, Matrix.mul_one]
  rw [this]; exact K2 (⟨g, hg⟩, i, j)

end PL.N1

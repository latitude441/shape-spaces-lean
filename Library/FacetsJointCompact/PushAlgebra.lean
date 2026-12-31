/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
W is numbered by en. P_k(a) = the sum of a_i with en i < k (`ps`). The rounded vector R_u(b) = (floor(n P_(i+1)(b) + u) - floor(n P_i(b) + u)) / n (`Rd`).

The algebra of the interpolation of lemma 7.2.
pl_gap: if a, b are on the same side of all differences of the forms, a form that is the smallest at a + b is the smallest at a and at b. be_int: R_u(b) = d/n for u in [0, 1) holds exactly if P_k(d) <= n P_k(b) + u < P_k(d) + 1 for all k (telescope), an interval of length beta_d(b). rd_mean: the integral of floor(x + u) over [0, 1) is x.  rd_var: floor is monotone, so the integral of |floor(x+u) - floor(x'+u)| is |x - x'|.

=== STATEMENTS
* ps, Rd, pl_gap, be_int, rd_mean, rd_var : The algebra of the interpolation of lemma 7.2. W is numbered by en. P_k(a) = the sum of a_i with en i < k (`ps`). The rounded vector R_u(b) = (floor(n P_(i+1)(b) + u) - floor(n P_i(b) + u)) / n (`Rd`).
* rd_iff : The interval of the shifts u with n R_u(b) = d
-/

/-! # Facets joint compact: push algebra

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix MeasureTheory

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm

section

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ## Piecewise linear functions -/
/-- max(0, min_k f_k(a) - max_k g_k(a)) -/
noncomputable def gap {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → W → ℝ) (a : W → ℝ) : ℝ :=
  max 0 ((Finset.univ.inf' Finset.univ_nonempty fun k => f k ⬝ᵥ a) - Finset.univ.sup' Finset.univ_nonempty fun k => g k ⬝ᵥ a)

theorem inf_at {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (i : ι) (h : ∀ k, f i ≤ f k) : Finset.univ.inf' Finset.univ_nonempty f = f i :=
  le_antisymm (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_inf' _ _ fun k _ => h k)

theorem sup_at {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (i : ι) (h : ∀ k, f k ≤ f i) : Finset.univ.sup' Finset.univ_nonempty f = f i :=
  le_antisymm (Finset.sup'_le _ _ fun k _ => h k) (Finset.le_sup' _ (Finset.mem_univ i))

theorem same_side {x y : ℝ} (h : 0 ≤ x * y) (s : 0 ≤ x + y) : 0 ≤ x ∧ 0 ≤ y := by
  constructor <;> by_contra q <;> push Not at q <;> nlinarith

theorem max_same {x y : ℝ} (h : 0 ≤ x * y) : max 0 (x + y) = max 0 x + max 0 y := by
  rcases le_total 0 x with a | a <;> rcases le_total 0 y with b | b
  · rw [max_eq_right a, max_eq_right b, max_eq_right (add_nonneg a b)]
  · rcases eq_or_lt_of_le a with c | c
    · rw [← c]; simp
    · have : y = 0 := le_antisymm b (by by_contra q; push Not at q; nlinarith)
      rw [this]; simp
  · rcases eq_or_lt_of_le b with c | c
    · rw [← c]; simp
    · have : x = 0 := le_antisymm a (by by_contra q; push Not at q; nlinarith)
      rw [this]; simp
  · rw [max_eq_left a, max_eq_left b, max_eq_left (by linarith)]; simp

theorem pl_gap {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → W → ℝ) : PL (gap f g) := by
  classical
  refine ⟨(Finset.univ.image fun p : ι × ι => f p.1 - f p.2) ∪ (Finset.univ.image fun p : ι × ι => g p.1 - g p.2) ∪ (Finset.univ.image fun p : ι × ι => f p.1 - g p.2), fun a b h => ?_, fun t a ht => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min fun k => f k ⬝ᵥ (a + b)
    obtain ⟨j, hj⟩ := Finite.exists_max fun k => g k ⬝ᵥ (a + b)
    have hf : ∀ k, f i ⬝ᵥ a ≤ f k ⬝ᵥ a ∧ f i ⬝ᵥ b ≤ f k ⬝ᵥ b := fun k => by
      have h1 := h (f k - f i) (by simp only [Finset.mem_union, Finset.mem_image]; exact .inl (.inl ⟨(k, i), Finset.mem_univ _, rfl⟩))
      have h2 := hi k
      simp only [dotProduct_add] at h2
      rw [sub_dotProduct, sub_dotProduct] at h1
      have := same_side h1 (by linarith)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hg : ∀ k, g k ⬝ᵥ a ≤ g j ⬝ᵥ a ∧ g k ⬝ᵥ b ≤ g j ⬝ᵥ b := fun k => by
      have h1 := h (g j - g k) (by simp only [Finset.mem_union, Finset.mem_image]; exact .inl (.inr ⟨(j, k), Finset.mem_univ _, rfl⟩))
      have h2 := hj k
      simp only [dotProduct_add] at h2
      rw [sub_dotProduct, sub_dotProduct] at h1
      have := same_side h1 (by linarith)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have h3 := h (f i - g j) (by simp only [Finset.mem_union, Finset.mem_image]; exact .inr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    rw [sub_dotProduct, sub_dotProduct] at h3
    unfold gap
    rw [inf_at _ i hi, sup_at _ j hj, inf_at _ i fun k => (hf k).1, inf_at _ i fun k => (hf k).2, sup_at _ j fun k => (hg k).1, sup_at _ j fun k => (hg k).2, ← max_same h3]
    simp only [dotProduct_add]; congr 1; ring
  · obtain ⟨i, hi⟩ := Finite.exists_min fun k => f k ⬝ᵥ a
    obtain ⟨j, hj⟩ := Finite.exists_max fun k => g k ⬝ᵥ a
    unfold gap
    rw [inf_at (fun k => f k ⬝ᵥ a) i hi, sup_at (fun k => g k ⬝ᵥ a) j hj, inf_at (fun k => f k ⬝ᵥ (t • a)) i fun k => by simp only [dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hi k) ht,
      sup_at (fun k => g k ⬝ᵥ (t • a)) j fun k => by simp only [dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hj k) ht]
    simp only [dotProduct_smul, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_sub]

variable {N : ℕ} (en : W ≃ Fin N)

/-- the form of the partial sum -/
def pf (k : ℕ) : W → ℝ := fun i => if (en i : ℕ) < k then 1 else 0

/-- the partial sum: the coordinates with a number < k -/
def ps (k : ℕ) (a : W → ℝ) : ℝ := pf en k ⬝ᵥ a

theorem ps_eq (k : ℕ) (a : W → ℝ) : ps en k a = ∑ i, if (en i : ℕ) < k then a i else 0 := by
  unfold ps pf dotProduct; exact Finset.sum_congr rfl fun i _ => by by_cases q : (en i : ℕ) < k <;> simp [q]

theorem ps_zero (a : W → ℝ) : ps en 0 a = 0 := by rw [ps_eq]; simp

theorem ps_succ (i : W) (a : W → ℝ) : ps en (en i + 1) a = ps en (en i) a + a i := by
  classical
  rw [ps_eq, ps_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add (a := i) Finset.univ (fun j => if (en j : ℕ) < en i then a j else 0) (Finset.mem_univ i), ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : (en j : ℕ) ≠ en i := fun h => Finset.ne_of_mem_erase hj (en.injective (Fin.ext h))
  by_cases q : (en j : ℕ) < en i
  · rw [ite_eq_left q, ite_eq_left (by omega)]
  · rw [ite_eq_right q, ite_eq_right (by omega)]

theorem ps_mono {a : W → ℝ} (h : ∀ i, 0 ≤ a i) {k l : ℕ} (kl : k ≤ l) : ps en k a ≤ ps en l a := by
  rw [ps_eq, ps_eq]; refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> first | exact le_rfl | exact h i | omega

theorem ps_nn {a : W → ℝ} (h : ∀ i, 0 ≤ a i) (k : ℕ) : 0 ≤ ps en k a := by rw [← ps_zero en a]; exact ps_mono en h (Nat.zero_le k)

theorem ps_le {a : W → ℝ} (h : ∀ i, 0 ≤ a i) (k : ℕ) : ps en k a ≤ ∑ i, a i := by
  rw [ps_eq]; refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> first | exact le_rfl | exact h i

theorem ps_abs (k : ℕ) (a : W → ℝ) : |ps en k a| ≤ Fintype.card W * ‖a‖ := by
  rw [ps_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : W, ‖a‖ := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact norm_le_pi_norm a i
        · rw [abs_zero]; exact norm_nonneg _
    _ = _ := by simp

theorem ps_sub (k : ℕ) (a b : W → ℝ) : ps en k (a - b) = ps en k a - ps en k b := dotProduct_sub _ _ _

theorem ps_tel (Z : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) : ps en k (fun i => Z (en i + 1) - Z (en i)) = Z k - Z 0 := by
  rw [ps_eq, en.sum_comp fun j : Fin N => if (j : ℕ) < k then Z (j + 1) - Z j else 0, Fin.sum_univ_eq_sum_range (fun j => if j < k then Z (j + 1) - Z j else 0) N, ← Finset.sum_range_sub Z k, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-! ## The functions beta_d and the rounded vector -/
/-- the list d as a real vector -/
def dv {n : ℕ} (d : W → Fin (n + 1)) : W → ℝ := fun i => ((d i : ℕ) : ℝ)

/-- the forms s (P_k(d) + 1) - n P_k(a) and s P_k(d) - n P_k(a), s = sum a -/
def hiF {n : ℕ} (d : W → Fin (n + 1)) (k : Fin (N + 1)) : W → ℝ := (ps en k (dv d) + 1) • (fun _ => 1) - (n : ℝ) • pf en k

def loF {n : ℕ} (d : W → Fin (n + 1)) (k : Fin (N + 1)) : W → ℝ := ps en k (dv d) • (fun _ => 1) - (n : ℝ) • pf en k

/-- beta_d -/
noncomputable def be {n : ℕ} (d : W → Fin (n + 1)) : (W → ℝ) → ℝ := gap (hiF en d) (loF en d)

theorem be_pl {n : ℕ} (d : W → Fin (n + 1)) : PL (be en d) := pl_gap _ _

theorem one_dot (a : W → ℝ) : (fun _ => (1 : ℝ)) ⬝ᵥ a = ∑ i, a i := by simp [dotProduct]

theorem hiF_dot {n : ℕ} (d : W → Fin (n + 1)) (k : Fin (N + 1)) (a : W → ℝ) : hiF en d k ⬝ᵥ a = (ps en k (dv d) + 1) * ∑ i, a i - n * ps en k a := by
  unfold hiF; rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, one_dot]; rfl

theorem loF_dot {n : ℕ} (d : W → Fin (n + 1)) (k : Fin (N + 1)) (a : W → ℝ) : loF en d k ⬝ᵥ a = ps en k (dv d) * ∑ i, a i - n * ps en k a := by
  unfold loF; rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, one_dot]; rfl

/-- the rounded vector -/
noncomputable def Rd (n : ℕ) (u : ℝ) (b : W → ℝ) : W → ℝ := fun i => ((⌊(n : ℝ) * ps en (en i + 1) b + u⌋ : ℝ) - (⌊(n : ℝ) * ps en (en i) b + u⌋ : ℝ)) / n

theorem rd_nn {n : ℕ} (u : ℝ) {b : W → ℝ} (h : ∀ i, 0 ≤ b i) (i : W) : 0 ≤ Rd en n u b i := by
  refine div_nonneg (sub_nonneg.2 (Int.cast_le.2 (Int.floor_le_floor ?_))) (Nat.cast_nonneg n)
  have := ps_mono en h (Nat.le_succ (en i : ℕ))
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) n)
  simpa using this

theorem rd_zero {n : ℕ} (u : ℝ) {b : W → ℝ} {i : W} (h : b i = 0) : Rd en n u b i = 0 := by unfold Rd; rw [ps_succ, h, add_zero, sub_self, zero_div]

theorem rd_near {n : ℕ} (n0 : 0 < n) (u : ℝ) (b : W → ℝ) : ‖Rd en n u b - b‖ ≤ 1 / n := by
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, show Rd en n u b i - b i = ((⌊(n : ℝ) * ps en (en i + 1) b + u⌋ : ℝ) - (⌊(n : ℝ) * ps en (en i) b + u⌋ : ℝ) - n * b i) / n by unfold Rd; field_simp, abs_div, abs_of_pos n1]
  refine div_le_div_of_nonneg_right ?_ n1.le
  have a1 := Int.floor_le (n * ps en (en i + 1) b + u); have a2 := Int.lt_floor_add_one (n * ps en (en i + 1) b + u)
  have a3 := Int.floor_le (n * ps en (en i) b + u); have a4 := Int.lt_floor_add_one (n * ps en (en i) b + u)
  have a5 : n * ps en (en i + 1) b = n * ps en (en i) b + n * b i := by rw [ps_succ]; ring
  rw [abs_le]; constructor <;> linarith

/-- the interval of the shifts u with n R_u(b) = d -/
theorem rd_iff {n : ℕ} (n0 : 0 < n) {b : W → ℝ} (d : W → Fin (n + 1)) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    (∀ k : Fin (N + 1), ps en k (dv d) ≤ n * ps en k b + u ∧ n * ps en k b + u < ps en k (dv d) + 1) ↔ Rd en n u b = (1 / n : ℝ) • dv d := by
  have n1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
  constructor
  · intro h
    have fl : ∀ k ≤ N, (⌊(n : ℝ) * ps en k b + u⌋ : ℝ) = ps en k (dv d) := fun k hk => by
      have q := h ⟨k, Nat.lt_succ_of_le hk⟩
      have : ps en k (dv d) = ((∑ i, if (en i : ℕ) < k then (d i : ℕ) else 0 : ℕ) : ℝ) := by
        rw [ps_eq]; push_cast; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [dv]
      simp only at q
      rw [this] at q ⊢
      have fe : ⌊(n : ℝ) * ps en k b + u⌋ = ((∑ i, if (en i : ℕ) < k then (d i : ℕ) else 0 : ℕ) : ℤ) := Int.floor_eq_iff.2 (by push_cast at q ⊢; exact q)
      rw [fe]; push_cast; rfl
    funext i
    unfold Rd
    rw [fl _ (en i).2, fl _ (en i).2.le, ps_succ, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  · intro h k
    have e : dv d = fun i => (fun j : ℕ => (⌊(n : ℝ) * ps en j b + u⌋ : ℝ)) (en i + 1) - (fun j : ℕ => (⌊(n : ℝ) * ps en j b + u⌋ : ℝ)) (en i) := by
      funext i; have := congrFun h i; unfold Rd at this; rw [Pi.smul_apply, smul_eq_mul] at this; field_simp at this; exact this.symm
    have z : (⌊(n : ℝ) * ps en 0 b + u⌋ : ℝ) = 0 := by
      rw [ps_zero, mul_zero, zero_add, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩, Int.cast_zero]
    rw [e, ps_tel en (fun j : ℕ => (⌊(n : ℝ) * ps en j b + u⌋ : ℝ)) (Nat.lt_succ_iff.1 k.2)]; simp only [z, sub_zero]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem rd_ex {n : ℕ} (n0 : 0 < n) {b : W → ℝ} (h : ∀ i, 0 ≤ b i) (s : ∑ i, b i = 1) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : ∃ d : W → Fin (n + 1), Rd en n u b = (1 / n : ℝ) • dv d := by
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have fn : ∀ k, 0 ≤ ⌊(n : ℝ) * ps en k b + u⌋ := fun k => Int.floor_nonneg.2 (add_nonneg (mul_nonneg n1.le (ps_nn en h k)) h0)
  have fu : ∀ k, ⌊(n : ℝ) * ps en k b + u⌋ < n + 1 := fun k => Int.floor_lt.2 (by
    have := mul_le_mul_of_nonneg_left (s ▸ ps_le en h k) n1.le
    push_cast; linarith)
  have D : ∀ i, 0 ≤ ⌊(n : ℝ) * ps en (en i + 1) b + u⌋ - ⌊(n : ℝ) * ps en (en i) b + u⌋ := fun i => by
    have := mul_le_mul_of_nonneg_left (ps_mono en h (Nat.le_succ (en i : ℕ))) n1.le
    have := Int.floor_le_floor (add_le_add_left this u)
    simpa using this
  refine ⟨fun i => ⟨(⌊(n : ℝ) * ps en (en i + 1) b + u⌋ - ⌊(n : ℝ) * ps en (en i) b + u⌋).toNat, by have := fn (en i); have := fu (en i + 1); have := D i; omega⟩, ?_⟩
  funext i
  have := D i
  have e : (((⌊(n : ℝ) * ps en (en i + 1) b + u⌋ - ⌊(n : ℝ) * ps en (en i) b + u⌋).toNat : ℕ) : ℝ) = (⌊(n : ℝ) * ps en (en i + 1) b + u⌋ : ℝ) - (⌊(n : ℝ) * ps en (en i) b + u⌋ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg this]; push_cast; ring
  simp only [Pi.smul_apply, smul_eq_mul, dv]; rw [e]; unfold Rd; ring

/-- the interval of d -/
noncomputable def Id {n : ℕ} (b : W → ℝ) (d : W → Fin (n + 1)) : Set ℝ :=
  Set.Ico (Finset.univ.sup' Finset.univ_nonempty fun k => loF en d k ⬝ᵥ b) (Finset.univ.inf' Finset.univ_nonempty fun k => hiF en d k ⬝ᵥ b)

theorem mem_Id {n : ℕ} {b : W → ℝ} (s : ∑ i, b i = 1) (d : W → Fin (n + 1)) (u : ℝ) :
    u ∈ Id en b d ↔ ∀ k : Fin (N + 1), ps en k (dv d) ≤ n * ps en k b + u ∧ n * ps en k b + u < ps en k (dv d) + 1 := by
  unfold Id
  rw [Set.mem_Ico, Finset.sup'_le_iff, Finset.lt_inf'_iff, ← forall₂_and]
  refine ⟨fun h k => ?_, fun h k _ => ?_⟩
  · have := h k (Finset.mem_univ k); rw [loF_dot, hiF_dot, s] at this; constructor <;> linarith [this.1, this.2]
  · have := h k; rw [loF_dot, hiF_dot, s]; constructor <;> linarith [this.1, this.2]

theorem Id_sub {n : ℕ} {b : W → ℝ} (s : ∑ i, b i = 1) (d : W → Fin (n + 1)) : Id en b d ⊆ Set.Ico 0 1 := fun u h => by
  have := (mem_Id en s d u).1 h 0
  simp only [Fin.val_zero, ps_zero, mul_zero, zero_add] at this; exact this

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem rd_step {n : ℕ} (n0 : 0 < n) {b : W → ℝ} (h : ∀ i, 0 ≤ b i) (s : ∑ i, b i = 1) (g : (W → ℝ) → V) :
    Set.EqOn (fun u => g (Rd en n u b)) (fun u => ∑ d : W → Fin (n + 1), (Id en b d).indicator (fun _ => g ((1 / n : ℝ) • dv d)) u) (Set.Ico 0 1) := fun u hu => by
  obtain ⟨d, hd⟩ := rd_ex en n0 h s hu.1 hu.2
  have k : ∀ d', u ∈ Id en b d' ↔ Rd en n u b = (1 / n : ℝ) • dv d' := fun d' => (mem_Id en s d' u).trans (rd_iff en n0 d' hu.1 hu.2)
  simp only
  rw [Finset.sum_eq_single d (fun d' _ q => Set.indicator_of_notMem (fun m => q ?_) _) fun q => absurd (Finset.mem_univ d) q, Set.indicator_of_mem ((k d).2 hd), hd]
  have e := ((k d').1 m).symm.trans hd
  have n1 : (1 / n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 n0.ne')
  have e2 := smul_right_injective _ n1 e
  funext i; exact Fin.ext (Nat.cast_injective (congrFun e2 i))

theorem rd_integrable {n : ℕ} (n0 : 0 < n) {b : W → ℝ} (h : ∀ i, 0 ≤ b i) (s : ∑ i, b i = 1) (g : (W → ℝ) → V) : IntegrableOn (fun u => g (Rd en n u b)) (Set.Ico (0 : ℝ) 1) := by
  refine IntegrableOn.congr_fun ?_ (rd_step en n0 h s g).symm measurableSet_Ico
  refine integrable_finsetSum _ fun d _ => ?_
  exact (integrableOn_const (by simp)).indicator measurableSet_Ico

/-- the sum with the functions beta_d is a mean over the shifts u -/
theorem be_int {n : ℕ} (n0 : 0 < n) {b : W → ℝ} (h : ∀ i, 0 ≤ b i) (s : ∑ i, b i = 1) (g : (W → ℝ) → V) :
    ∑ d : W → Fin (n + 1), be en d b • g ((1 / n : ℝ) • dv d) = ∫ u in Set.Ico (0 : ℝ) 1, g (Rd en n u b) := by
  have J : ∀ d ∈ (Finset.univ : Finset (W → Fin (n + 1))), Integrable (fun u => (Id en b d).indicator (fun _ => g ((1 / n : ℝ) • dv d)) u) (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun d _ => (integrableOn_const (by simp)).indicator measurableSet_Ico
  rw [setIntegral_congr_fun measurableSet_Ico (rd_step en n0 h s g), integral_finsetSum _ J]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [setIntegral_indicator (show MeasurableSet (Id en b d) from measurableSet_Ico), Set.inter_eq_right.2 (Id_sub en s d), setIntegral_const]
  unfold Id; rw [Real.volume_real_Ico, max_comm]; rfl

/-! ## The mean and the variation -/
theorem fl_ind (x : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : (⌊x + u⌋ : ℝ) = ⌊x⌋ + (Set.Ico (1 - Int.fract x) 1).indicator (fun _ => (1 : ℝ)) u := by
  have e := Int.floor_add_fract x; have f0 := Int.fract_nonneg x; have f1 := Int.fract_lt_one x
  by_cases q : 1 - Int.fract x ≤ u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ico (1 - Int.fract x) 1 from ⟨q, hu.2⟩), show ⌊x + u⌋ = ⌊x⌋ + 1 from Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [hu.2]⟩]; push_cast; ring
  · push Not at q
    rw [Set.indicator_of_notMem (show u ∉ Set.Ico (1 - Int.fract x) 1 from fun m => absurd m.1 (not_le.2 q)), show ⌊x + u⌋ = ⌊x⌋ from Int.floor_eq_iff.2 ⟨by linarith [hu.1], by linarith⟩]; ring

theorem fl_intg (x : ℝ) : IntegrableOn (fun u => (⌊x + u⌋ : ℝ)) (Set.Ico (0 : ℝ) 1) := by
  refine IntegrableOn.congr_fun ?_ (fun u hu => (fl_ind x hu).symm) measurableSet_Ico
  exact (integrableOn_const (by simp)).add ((integrableOn_const (by simp)).indicator measurableSet_Ico)

theorem fl_int (x : ℝ) : ∫ u in Set.Ico (0 : ℝ) 1, (⌊x + u⌋ : ℝ) = x := by
  have f0 := Int.fract_nonneg x; have f1 := Int.fract_lt_one x
  rw [setIntegral_congr_fun measurableSet_Ico fun u hu => fl_ind x hu, integral_add (integrableOn_const (by simp)) ((integrableOn_const (by simp)).indicator measurableSet_Ico), setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.2 (Set.Ico_subset_Ico_left (by linarith)), setIntegral_const, setIntegral_const, Real.volume_real_Ico, Real.volume_real_Ico, max_eq_left (by linarith), max_eq_left (by linarith)]
  simp only [smul_eq_mul]; linarith [Int.floor_add_fract x]

theorem fl_var (x y : ℝ) : ∫ u in Set.Ico (0 : ℝ) 1, |(⌊x + u⌋ : ℝ) - ⌊y + u⌋| = |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, ← this y x (le_of_not_ge h)]; exact integral_congr_ae (Filter.Eventually.of_forall fun u => abs_sub_comm _ _)
  have : ∀ u, |(⌊x + u⌋ : ℝ) - ⌊y + u⌋| = (⌊x + u⌋ : ℝ) - ⌊y + u⌋ := fun u => abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 (Int.floor_le_floor (by linarith))))
  simp only [this]
  rw [integral_sub (fl_intg x) (fl_intg y), fl_int, fl_int, abs_of_nonneg (sub_nonneg.2 h)]

/-- the mean of the rounded vector is the vector -/
theorem rd_mean {n : ℕ} (n0 : 0 < n) {b : W → ℝ} (h : ∀ i, 0 ≤ b i) (s : ∑ i, b i = 1) : ∫ u in Set.Ico (0 : ℝ) 1, Rd en n u b = b := by
  have n1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
  funext i
  rw [eval_integral (μ := volume.restrict (Set.Ico (0 : ℝ) 1)) fun i => rd_integrable en n0 h s fun x => x i]
  unfold Rd
  rw [integral_div, integral_sub (fl_intg _) (fl_intg _), fl_int, fl_int, ps_succ]; field_simp; ring

/-- the total variation of the rounded vector -/
theorem rd_var {n : ℕ} (n0 : 0 < n) {b b' : W → ℝ} (h : ∀ i, 0 ≤ b i) (s : ∑ i, b i = 1) (h' : ∀ i, 0 ≤ b' i) (s' : ∑ i, b' i = 1) :
    IntegrableOn (fun u => ‖Rd en n u b - Rd en n u b'‖) (Set.Ico (0 : ℝ) 1) ∧ ∫ u in Set.Ico (0 : ℝ) 1, ‖Rd en n u b - Rd en n u b'‖ ≤ 2 * (Fintype.card W) ^ 2 * ‖b - b'‖ := by
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have I0 : IntegrableOn (fun u => ‖Rd en n u b - Rd en n u b'‖) (Set.Ico (0 : ℝ) 1) := ((rd_integrable en n0 h s id).sub (rd_integrable en n0 h' s' id)).norm
  refine ⟨I0, ?_⟩
  let q : ℕ → ℝ → ℝ := fun k u => |(⌊(n : ℝ) * ps en k b + u⌋ : ℝ) - ⌊(n : ℝ) * ps en k b' + u⌋|
  have qi : ∀ k, IntegrableOn (q k) (Set.Ico (0 : ℝ) 1) := fun k => ((fl_intg _).sub (fl_intg _)).abs
  have qv : ∀ k, ∫ u in Set.Ico (0 : ℝ) 1, q k u ≤ n * (Fintype.card W * ‖b - b'‖) := fun k => by
    simp only [q]; rw [fl_var, ← mul_sub, abs_mul, abs_of_pos n1, ← ps_sub]; exact mul_le_mul_of_nonneg_left (ps_abs en k _) n1.le
  have bd : ∀ u, ‖Rd en n u b - Rd en n u b'‖ ≤ ∑ i, (q (en i + 1) u + q (en i) u) / n := fun u => by
    have nn : ∀ i : W, 0 ≤ (q (en i + 1) u + q (en i) u) / n := fun i => div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) n1.le
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => nn i)).2 fun i => le_trans ?_ (Finset.single_le_sum (f := fun i => (q (en i + 1) u + q (en i) u) / n) (fun i _ => nn i) (Finset.mem_univ i))
    simp only [Pi.sub_apply, Rd, Real.norm_eq_abs, q]
    rw [← sub_div, abs_div, abs_of_pos n1]
    refine div_le_div_of_nonneg_right ?_ n1.le
    rw [sub_sub_sub_comm]; exact abs_sub _ _
  have J : ∀ i ∈ (Finset.univ : Finset W), Integrable (fun u => (q (en i + 1) u + q (en i) u) / n) (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun i _ => ((qi _).add (qi _)).div_const _
  calc _ ≤ ∫ u in Set.Ico (0 : ℝ) 1, ∑ i, (q (en i + 1) u + q (en i) u) / n := integral_mono I0 (integrable_finsetSum _ J) bd
    _ = ∑ i : W, ((∫ u in Set.Ico (0 : ℝ) 1, q (en i + 1) u) + ∫ u in Set.Ico (0 : ℝ) 1, q (en i) u) / n := by
        rw [integral_finsetSum _ J]; exact Finset.sum_congr rfl fun i _ => by rw [integral_div, integral_add (qi _) (qi _)]
    _ ≤ ∑ _i : W, 2 * (Fintype.card W * ‖b - b'‖) := Finset.sum_le_sum fun i _ => by
        rw [div_le_iff₀ n1]; linarith [qv (en i + 1), qv (en i)]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end

end PT4.Jq

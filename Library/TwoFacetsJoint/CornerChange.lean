/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Triangular
public import Library.FacetEveryDimension.PrismFlag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
g a family of 3-polytopes with one face list L (`Fac3`), l > 0 on g.

All corners of a family of 3-polytopes have similar frames.
The forms of the faces of a flag make its mean points triangular. Two flags that differ in the face j: `Tr.flip` with r = the form of the new face (e = -1, so each such change reverses the orientation). Flags are connected by such changes. The vertices a, b, c, d of the corner and the mean points of its flag are triangular for the same forms: `tr_sim`. {a, b} is a face: the sum of the forms of the facets through a and b.

Notes on the statements. The flag path is chosen at one point y0; it is the same for each y, because L is constant. For S empty the statements are not made here. No cited theorem.

=== STATEMENTS
* tup, flag_flip, flag_sim, cor_ch, cor_flag, cor_sim : All corners of a family of 3-polytopes have similar frames. g a family of 3-polytopes with one face list L (`Fac3`), l > 0 on g.
* cor_tr : The four normalized corner vertices are a triangular list for the forms of the flag
-/

/-! # Two facets joint: corner change

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Jf PT4.GConv PT4.Dm.Prm

attribute [local instance] Classical.propDecidable

section

variable {V : Type} [Fintype V]

noncomputable def wt (Z : Set V) : ℝ := ∑ v, if v ∈ Z then (1 : ℝ) else 0

theorem wt_pos {Z : Set V} (h : Z.Nonempty) : 0 < wt Z := by
  obtain ⟨v, hv⟩ := h
  exact Finset.sum_pos' (fun u _ => by split_ifs; exacts [zero_le_one, le_rfl]) ⟨v, Finset.mem_univ v, by rw [ite_eq_left hv]; exact one_pos⟩

/-- the mean of the normalized vertices of the face Z -/
noncomputable def pm (l : EV 5) (g : V → EV 5) (Z : Set V) : EV 5 := (wt Z)⁻¹ • ∑ v, if v ∈ Z then nr l g v else 0

variable {l : EV 5} {g : V → EV 5} {Z : Set V}

theorem pm_dot (q : EV 5) : q ⬝ᵥ pm l g Z = (wt Z)⁻¹ * ∑ v, if v ∈ Z then (l ⬝ᵥ g v)⁻¹ * (q ⬝ᵥ g v) else 0 := by
  unfold pm nr
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]; congr 1
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

theorem pm_mem : pm l g Z ∈ Submodule.span ℝ (Set.range g) := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ => ?_)
  split_ifs; exacts [Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩), Submodule.zero_mem _]

theorem pm_zero {q : EV 5} (h : ∀ v ∈ Z, q ⬝ᵥ g v = 0) : q ⬝ᵥ pm l g Z = 0 := by
  rw [pm_dot, Finset.sum_eq_zero fun v _ => ?_, mul_zero]
  split_ifs with k; exacts [by rw [h v k, mul_zero], rfl]

theorem pm_pos (a1 : ∀ v, 0 < l ⬝ᵥ g v) {q : EV 5} (h : ∀ v, 0 ≤ q ⬝ᵥ g v) (ex : ∃ v ∈ Z, 0 < q ⬝ᵥ g v) : 0 < q ⬝ᵥ pm l g Z := by
  obtain ⟨v, hv, hq⟩ := ex
  rw [pm_dot]
  refine mul_pos (inv_pos.2 (wt_pos ⟨v, hv⟩)) (Finset.sum_pos' (fun u _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩)
  · split_ifs; exacts [mul_nonneg (inv_pos.2 (a1 u)).le (h u), le_rfl]
  · rw [ite_eq_left hv]; exact mul_pos (inv_pos.2 (a1 v)) hq

theorem pm_one (a1 : ∀ v, 0 < l ⬝ᵥ g v) (h : Z.Nonempty) : l ⬝ᵥ pm l g Z = 1 := by
  rw [pm_dot]
  have : (∑ v, if v ∈ Z then (l ⬝ᵥ g v)⁻¹ * (l ⬝ᵥ g v) else 0) = wt Z := Finset.sum_congr rfl fun v _ => by rw [inv_mul_cancel₀ (a1 v).ne']
  rw [this, inv_mul_cancel₀ (wt_pos h).ne']

theorem nr_one (a1 : ∀ v, 0 < l ⬝ᵥ g v) (v : V) : l ⬝ᵥ nr l g v = 1 := by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (a1 v).ne']

end

section

variable {V : Type} [Fintype V] {L : Set (Set V)}

structure FlagL (L : Set (Set V)) (Z : ℕ → Set V) : Prop where
  mem : ∀ i, i ≤ 4 → Z i ∈ L
  lt : ∀ i j, i < j → j ≤ 4 → Z i ⊂ Z j

/-- the points of a flag -/
noncomputable def tup (l : EV 5) (g : V → EV 5) (Z : ℕ → Set V) : Fin 4 → EV 5 := fun j => pm l g (Z (j.1 + 1))

theorem flag_tr {l : EV 5} {g : V → EV 5} (K : Fac3 L g) (a1 : ∀ v, 0 < l ⬝ᵥ g v) {Z : ℕ → Set V} (H : FlagL L Z) :
    ∃ q : Fin 3 → EV 5, (∀ i, ∀ v ∈ Z (i.1 + 1), q i ⬝ᵥ g v = 0) ∧ (∀ (i : Fin 3) v, v ∉ Z (i.1 + 1) → 0 < q i ⬝ᵥ g v) ∧ (∀ i v, 0 ≤ q i ⬝ᵥ g v) ∧ Tr (Submodule.span ℝ (Set.range g)) l q (tup l g Z) := by
  have ex : ∀ i : Fin 3, Fc g (Z (i.1 + 1)) := fun i => (K.ls _).2 (H.mem _ (by omega))
  choose q h1 h2 using ex
  have nn : ∀ i v, 0 ≤ q i ⬝ᵥ g v := fun i v => by by_cases k : v ∈ Z (i.1 + 1); exacts [(h1 i v k).ge, (h2 i v k).le]
  have ne : ∀ j : Fin 4, (Z (j.1 + 1)).Nonempty := fun j => by
    obtain ⟨v, hv, -⟩ := Set.exists_of_ssubset (H.lt 0 (j.1 + 1) (by omega) (by omega)); exact ⟨v, hv⟩
  refine ⟨q, h1, h2, nn, fun j => pm_mem, fun j => pm_one a1 (ne j), fun i j hj => pm_zero fun v hv => h1 i v ?_, fun i j hj => ?_⟩
  · have hj : j.1 ≤ i.1 := hj
    rcases hj.lt_or_eq with k | k
    · exact (H.lt (j.1 + 1) (i.1 + 1) (by omega) (by omega)).1 hv
    · rwa [k] at hv
  · have hj : i.1 < j.1 := hj
    obtain ⟨v, hv, hn⟩ := Set.exists_of_ssubset (H.lt (i.1 + 1) (j.1 + 1) (by omega) (by omega))
    exact pm_pos a1 (nn i) ⟨v, hv, h2 i v hn⟩

variable {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)} {g : S → V → EV 5} {l : S → EV 5}

theorem nr_cv (hF : FunCls F) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) (v : V) : CV F fun y => nr (l y) (g y) v :=
  CV.smul hF (hF.inv _ (CV.dot hF lr (gr v)) fun y => (a1 y v).ne') (gr v)

theorem tup_cv (hF : FunCls F) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) (Z : ℕ → Set V) (j) : CV F fun y => tup (l y) (g y) Z j := by
  refine CV.smul hF (r := fun _ => (wt (Z (j.1 + 1)))⁻¹) (hF.con _ (IsAlgebraic.inv ?_)) (CV.sum hF fun v => ?_)
  · have : wt (Z (j.1 + 1)) = ((∑ v, if v ∈ Z (j.1 + 1) then (1 : ℚ) else 0 : ℚ) : ℝ) := by unfold wt; rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [this]; exact isAlgebraic_algebraMap (A := ℝ) _
  · by_cases k : v ∈ Z (j.1 + 1)
    · simpa [k] using nr_cv hF gr lr a1 v
    · simpa [k] using CV.zero hF

/-- two flags that differ in one face -/
theorem flag_flip (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (K : ∀ y, Fac3 L (g y)) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) {Z Z' : ℕ → Set V} (H : FlagL L Z) (H' : FlagL L Z') (j : Fin 3) (e : ∀ i, i ≤ 4 → i ≠ j.1 + 1 → Z i = Z' i)
    (n1 : ¬ Z (j.1 + 1) ⊆ Z' (j.1 + 1)) (n2 : ¬ Z' (j.1 + 1) ⊆ Z (j.1 + 1)) : Sim G (fun y => df (tup (l y) (g y) Z)) fun y => df (tup (l y) (g y) Z') := by
  have T := fun y => flag_tr (K y) (a1 y) H
  have T' := fun y => flag_tr (K y) (a1 y) H'
  refine pt_step h (tup_cv h.hF gr lr a1 Z) (tup_cv h.hF gr lr a1 Z') (fun y => (T y).choose_spec.2.2.2.li) j.castSucc (fun y i hi => ?_) (.inr rfl) fun y => ?_
  · have : i.1 ≠ j.1 := fun q => hi (Fin.ext q)
    show pm _ _ _ = pm _ _ _
    rw [e (i.1 + 1) (by omega) (by omega)]
  · obtain ⟨q, h1, h2, nn, T⟩ := T y
    obtain ⟨q', h1', h2', nn', T'⟩ := T' y
    refine T.flip (K y).rk j (r := q' j) (T'.mem _) (T'.one _) (fun i hi => pm_zero fun v hv => h1 i v ?_) (pm_pos (a1 y) (nn j) ?_) (fun i hi => pm_zero fun v hv => h1' j v ?_) (fun i hi => pm_pos (a1 y) (nn' j) ?_) (T'.z j _ le_rfl)
    · have hi : j.1 < i.1 := hi
      rw [e (i.1 + 1) (by omega) (by omega)]
      exact (H'.lt (j.1 + 1) (i.1 + 1) (by omega) (by omega)).1 hv
    · obtain ⟨v, hv, hn⟩ := Set.not_subset.1 n2
      exact ⟨v, hv, h2 j v hn⟩
    · have hi : i.1 < j.1 := hi
      rw [e (i.1 + 1) (by omega) (by omega)] at hv
      exact (H'.lt (i.1 + 1) (j.1 + 1) (by omega) (by omega)).1 hv
    · have hi : j.1 ≤ i.1 := hi
      rcases hi.lt_or_eq with k | k
      · obtain ⟨v, hv, hn⟩ := Set.exists_of_ssubset (H'.lt (j.1 + 1) (i.1 + 1) (by omega) (by omega))
        exact ⟨v, by rw [e (i.1 + 1) (by omega) (by omega)]; exact hv, h2' j v hn⟩
      · obtain ⟨v, hv, hn⟩ := Set.not_subset.1 n1
        exact ⟨v, by rw [← k]; exact hv, h2' j v hn⟩

theorem fc_vf {m : ℕ} {x : V → EV m} {Z : Set V} : Vf x Z ↔ Fc x Z :=
  ⟨fun ⟨φ, h1, h2⟩ => ⟨dv φ, fun v hv => by rw [dv_dot]; exact h1 v hv, fun v hv => by rw [dv_dot]; exact h2 v hv⟩, fun ⟨q, h1, h2⟩ => ⟨vd q, h1, h2⟩⟩

theorem ch_flag {x : V → EV 5} (K : Fac3 L x) {Z : ℕ → Set V} (c : Ch x 4 Z) : FlagL L Z := by
  refine ⟨fun i hi => (K.ls _).1 (fc_vf.1 (c.1 i hi).1), fun i j hij hj => ssub (x := x) ?_ (c.2 i j hij.le hj)⟩
  rw [(c.1 i (by omega)).2, (c.1 j hj).2]; exact hij

/-- ALL FLAGS have similar frames -/
theorem flag_sim [Nonempty S] (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (K : ∀ y, Fac3 L (g y)) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) (y0 : S) {Z Z' : ℕ → Set V} (c : Ch (g y0) 4 Z) (c' : Ch (g y0) 4 Z') (u : Z 4 = Set.univ) (u' : Z' 4 = Set.univ) :
    Sim G (fun y => df (tup (l y) (g y) Z)) fun y => df (tup (l y) (g y) Z') := by
  have p := conn_ch (fc_vf.2 (K y0).pt) 4 Set.univ Z Z' c c' u u'
  clear c' u'
  induction p with
  | refl => exact Sim.refl h.hG _
  | tail _ r ih =>
    refine ih.trans h.hG ?_
    rename_i W W' _
    obtain ⟨d, d', v, v', k, hk⟩ := r
    by_cases eq : W k = W' k ∨ k = 0 ∨ 4 ≤ k
    · have e : ∀ y, tup (l y) (g y) W = tup (l y) (g y) W' := fun y => funext fun j => by
        have : W (j.1 + 1) = W' (j.1 + 1) := by
          by_cases q : j.1 + 1 = k
          · rcases eq with eq | eq | eq
            · rw [q]; exact eq
            · omega
            · have : j.1 + 1 = 4 := by omega
              rw [this, v, v']
          · exact hk _ (by omega) q
        show pm _ _ _ = pm _ _ _
        rw [this]
      simp only [e]; exact Sim.refl h.hG _
    · push Not at eq
      obtain ⟨n, k0, k4⟩ := eq
      have hj : k - 1 < 3 := by omega
      have ek : k = (⟨k - 1, hj⟩ : Fin 3).1 + 1 := by show k = k - 1 + 1; omega
      have nc : ∀ {A B : ℕ → Set V}, Ch (g y0) 4 A → Ch (g y0) 4 B → A k ≠ B k → ¬ A k ⊆ B k := fun {A B} a b n s => by
        have := face_rk_lt (a.1 k (by omega)).1 (lt_of_le_of_ne s n)
        rw [(a.1 k (by omega)).2, (b.1 k (by omega)).2] at this; exact lt_irrefl _ this
      exact flag_flip h gr lr K a1 (ch_flag (K y0) d) (ch_flag (K y0) d') ⟨k - 1, hj⟩ (fun i hi q => hk i hi (ek ▸ q)) (ek ▸ nc d d' n) (ek ▸ nc d' d n.symm)

/-! ## 3. Corners -/
/-- the flag of a corner -/
def zc (a b : V) (A : Ft L) : ℕ → Set V
  | 0 => ∅
  | 1 => {a}
  | 2 => {a, b}
  | 3 => A.1
  | _ => Set.univ

theorem cor_ch {x : V → EV 5} (K : Fac3 L x) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) : Ch x 4 (zc a b A) := by
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  have f1 : Vf x {a} := fc_vf.2 (K.vt a)
  have f3 : Vf x A.1 := fc_vf.2 ((K.ls _).2 A.2.1)
  have f2 : Vf x {a, b} := by
    have ex : ∀ f : Ft L, Fc x f.1 := fun f => (K.ls _).2 f.2.1
    choose q h1 h2 using ex
    have nn : ∀ f v, 0 ≤ q f ⬝ᵥ x v := fun f v => by by_cases k : v ∈ f.1; exacts [(h1 f v k).ge, (h2 f v k).le]
    refine fc_vf.2 ⟨∑ f, if a ∈ f.1 ∧ b ∈ f.1 then q f else 0, fun v hv => ?_, fun v hv => ?_⟩
    · rw [sum_dotProduct]; refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with k
      · rcases hv with rfl | rfl; exacts [h1 f _ k.1, h1 f _ k.2]
      · exact zero_dotProduct _
    · rw [sum_dotProduct]
      have : ∃ f : Ft L, (a ∈ f.1 ∧ b ∈ f.1) ∧ v ∉ f.1 := by
        by_contra k; push Not at k
        rcases C.eb.2 v fun f h h' => k f ⟨h, h'⟩ with r | r
        exacts [hv (.inl r), hv (.inr r)]
      obtain ⟨f, hf, hn⟩ := this
      refine Finset.sum_pos' (fun f _ => ?_) ⟨f, Finset.mem_univ f, by rw [ite_eq_left hf]; exact h2 f v hn⟩
      split_ifs; exacts [nn f v, (zero_dotProduct _).ge]
  have s1 : ({a} : Set V) ⊂ {a, b} := ⟨fun v hv => .inl hv, fun s => C.eb.1 (s (.inr rfl))⟩
  have s2 : ({a, b} : Set V) ⊂ A.1 := ⟨by rintro v (rfl | rfl); exacts [C.Aa, C.Ab], fun s => by
    rcases s C.Ac with r | r; exacts [C.ec.1 r, C.bc r.symm]⟩
  have s3 : A.1 ⊂ Set.univ := lt_of_le_of_ne (Set.subset_univ _) A.2.2.1
  have s0 : (∅ : Set V) ⊂ {a} := ⟨Set.empty_subset _, fun s => s (rfl : a = a)⟩
  have r0 : rk x ∅ = 0 := rk_empty x
  have r4 : rk x Set.univ = 4 := by unfold rk; rw [Set.image_univ]; exact K.rk
  have t0 := face_rk_lt (fc_vf.2 K.pt) s0
  have t1 := face_rk_lt f1 s1
  have t2 := face_rk_lt f2 s2
  have t3 := face_rk_lt f3 s3
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · interval_cases i
    exacts [⟨fc_vf.2 K.pt, r0⟩, ⟨f1, by show rk x {a} = 1; omega⟩, ⟨f2, by show rk x {a, b} = 2; omega⟩, ⟨f3, by show rk x A.1 = 3; omega⟩, ⟨vf_univ x, r4⟩]
  · have mono : ∀ i, i < 4 → zc a b A i ⊆ zc a b A (i + 1) := fun i hi => by interval_cases i; exacts [s0.1, s1.1, s2.1, s3.1]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (mono (i + n) (by omega))

/-- the four normalized corner vertices are a triangular list for the forms of the flag -/
theorem cor_tr {x : V → EV 5} {l : EV 5} (K : Fac3 L x) (a1 : ∀ v, 0 < l ⬝ᵥ x v) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) {q : Fin 3 → EV 5}
    (h1 : ∀ i, ∀ v ∈ zc a b A (i.1 + 1), q i ⬝ᵥ x v = 0) (h2 : ∀ (i : Fin 3) v, v ∉ zc a b A (i.1 + 1) → 0 < q i ⬝ᵥ x v) : Tr (Submodule.span ℝ (Set.range x)) l q ![nr l x a, nr l x b, nr l x c, nr l x d] := by
  have dA : d ∉ A.1 := fun k => by rcases C.inA d C.ed k with r | r; exacts [C.bd r.symm, C.cd r.symm]
  have ca : c ≠ a := C.ec.1
  have da : d ≠ a := C.ed.1
  have np : ∀ (i : Fin 3) v, v ∉ zc a b A (i.1 + 1) → 0 < q i ⬝ᵥ nr l x v := fun i v hv => by
    unfold nr; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (a1 v)) (h2 i v hv)
  have nz : ∀ (i : Fin 3) v, v ∈ zc a b A (i.1 + 1) → q i ⬝ᵥ nr l x v = 0 := fun i v hv => by
    unfold nr; rw [dotProduct_smul, h1 i v hv, smul_zero]
  have n1b : b ∉ ({a} : Set V) := C.eb.1
  have n1c : c ∉ ({a} : Set V) := ca
  have n1d : d ∉ ({a} : Set V) := da
  have n2c : c ∉ ({a, b} : Set V) := by rintro (r | r); exacts [ca r, C.bc r.symm]
  have n2d : d ∉ ({a, b} : Set V) := by rintro (r | r); exacts [da r, C.bd r.symm]
  have z1 : ({a} : Set V) = zc a b A ((0 : Fin 3).1 + 1) := rfl
  have z2 : ({a, b} : Set V) = zc a b A ((1 : Fin 3).1 + 1) := rfl
  have z3 : A.1 = zc a b A ((2 : Fin 3).1 + 1) := rfl
  rw [z1] at n1b n1c n1d
  rw [z2] at n2c n2d
  rw [z3] at dA
  have m1 : a ∈ zc a b A ((0 : Fin 3).1 + 1) := z1 ▸ Set.mem_singleton a
  have m2 : a ∈ zc a b A ((1 : Fin 3).1 + 1) := z2 ▸ Set.mem_insert a _
  have m3 : b ∈ zc a b A ((1 : Fin 3).1 + 1) := z2 ▸ Set.mem_insert_of_mem a rfl
  have p1 := np 0 b n1b; have p2 := np 0 c n1c; have p3 := np 0 d n1d; have p4 := np 1 c n2c; have p5 := np 1 d n2d; have p6 := np 2 d dA
  have q1 := nz 0 a m1; have q2 := nz 1 a m2; have q3 := nz 1 b m3; have q4 := nz 2 a C.Aa; have q5 := nz 2 b C.Ab; have q6 := nz 2 c C.Ac
  refine ⟨fun j => ?_, fun j => ?_, fun i j hj => ?_, fun i j hj => ?_⟩
  · fin_cases j <;> exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · fin_cases j <;> exact nr_one a1 _
  · fin_cases i <;> fin_cases j <;> try exact absurd hj (by decide)
    exacts [q1, q2, q3, q4, q5, q6]
  · fin_cases i <;> fin_cases j <;> try exact absurd hj (by decide)
    exacts [p1, p2, p3, p4, p5, p6]

theorem frm_li {x : V → EV 5} {l : EV 5} (K : Fac3 L x) (a1 : ∀ v, 0 < l ⬝ᵥ x v) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) : LinearIndependent ℝ (frm l x a b c d) := by
  have T := flag_tr K a1 (ch_flag K (cor_ch K C))
  have T' := cor_tr K a1 C T.choose_spec.1 T.choose_spec.2.1
  have e : frm l x a b c d = df ![nr l x a, nr l x b, nr l x c, nr l x d] := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact df_li T'.li

/-- the frame of a corner is similar to the frame of its flag -/
theorem cor_flag [Nonempty S] (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (K : ∀ y, Fac3 L (g y)) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) :
    Sim G (fun y => frm (l y) (g y) a b c d) fun y => df (tup (l y) (g y) (zc a b A)) := by
  have T := fun y => flag_tr (K y) (a1 y) (ch_flag (K y) (cor_ch (K y) C))
  choose q h1 h2 nn T using T
  have := tr_sim h (fun y => (K y).rk) (p := fun y => ![nr (l y) (g y) a, nr (l y) (g y) b, nr (l y) (g y) c, nr (l y) (g y) d]) (fun i => by fin_cases i <;> exact nr_cv h.hF gr lr a1 _) (tup_cv h.hF gr lr a1 (zc a b A)) (fun y => cor_tr (K y) (a1 y) C (h1 y) (h2 y)) T
  exact this

/-- ALL CORNERS of a family have similar frames -/
theorem cor_sim [Nonempty S] (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (K : ∀ y, Fac3 L (g y)) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) {a b c d a' b' c' d' : V} {A B A' B' : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (C' : Cor (fun (f : Ft L) v => v ∈ f.1) a' b' c' d' A' B') :
    Sim G (fun y => frm (l y) (g y) a b c d) fun y => frm (l y) (g y) a' b' c' d' := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  have : Nonempty S := ⟨y0⟩
  exact (cor_flag h gr lr K a1 C).trans h.hG ((flag_sim h gr lr K a1 y0 (cor_ch (K y0) C) (cor_ch (K y0) C') rfl rfl).trans h.hG ((cor_flag h gr lr K a1 C').symm h.hG))

end

end PT4.Jl

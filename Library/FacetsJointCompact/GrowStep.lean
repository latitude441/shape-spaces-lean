/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.ExtensionReal
public import Library.FacetsJointCompact.SlabGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The change of the facets, and lemma B.
Sigma = the sum of the l_j, p = the sum of the vertices of X. For a number e > 0: B(v) = v + e sigma(v) p on X, A_j(v) = v + l_j(v)(e p - N_j) on the slab j. A_j is the identity on l_j = 0 and takes N_j to e p. The top K_v + sigma(K_v) N_j of the slab goes to K_v + e sigma(K_v) p = B(K_v), so the slabs stand on the facets of B(X). A vertex w of the slab goes to q + e t p, t = l_j(w), q = w - t N_j. With forms multiplied by positive numbers: a form m of X, not l_j, has at this point the value m(q) + e(..); a form phi of the slab j, not the top, has at z + e s p the value phi(N_j) l_j(z) + e(..); there is no term with e^2. phi(N_j) > 0 by (6.1), and = 1 for the bottom. l_j(z) > 0 at the vertices z of X outside K_j. `room`: m(q) > 0 if w is not on the top: the top form is a positive multiple of sigma - (1 + sigma(N)) l_j (here sigma > 0 on g_j is used), so sigma(q) > t; so q* = q + sigma(q) N is on the top facet and all other forms are > phi(w) >= 0 there; so q* minus a small multiple of a top vertex K_v + sigma(K_v) N with m(K_v) > 0 is a sum of top vertices with coefficients >= 0; go along N to l_j = 0: m(q) >= a positive multiple of m(K_v). So finitely many conditions a + e b > 0 with a > 0 are left; e in the class by `big`. `multi_glue` gives the polytope, and the table is constant because each other pair is > 0.

Notes on the statements. Lemma 6.1 has F_j in the relative interior of K_j and an inner point c_j; here both follow from the slab and from sigma > 0 on g_j. For S empty the statement is true and empty. Corollary 6.2 (a slab from a pair D, D' with a constant list of pairs of faces) is not in this module. No cited theorem.

=== STATEMENTS
* growStep, room : The change of the facets, and lemma B.
-/

/-! # Facets joint compact: grow step

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl PT4.Mf

/-- ONE POINT y: the vertices of the slab that are not on the top go, along N, into the relative interior of the facet K; and the form of the top -/
theorem room {m : ℕ} {W Φ W' Φ' U : Type} [Fintype W] [Fintype Φ] [Fintype W'] [Fintype Φ'] {x : W → EV m} {l : Φ → EV m} {x' : W' → EV m} {l' : Φ' → EV m} (P : Pol x l) (P' : Pol x' l') {f : Φ} {f0 f1 : Φ'} {K : U → EV m} {e : U → W} {e' : U → W'} {sg N : EV m}
    (xe : ∀ v, x (e v) = K v) (ze : ∀ w, l f ⬝ᵥ x w = 0 ↔ ∃ v, w = e v) (xe' : ∀ v, x' (e' v) = K v + (sg ⬝ᵥ K v) • N) (ze' : ∀ w, l' f1 ⬝ᵥ x' w = 0 ↔ ∃ v, w = e' v) (_lb : l' f0 = l f) (lN : l f ⬝ᵥ N = 1)
    (ph : ∀ k, k ≠ f1 → 0 < l' k ⬝ᵥ N) {w0 : W'} (h0 : l f ⬝ᵥ x' w0 = 0) (hs : 0 < sg ⬝ᵥ x' w0) :
    (∃ c : ℝ, 0 < c ∧ l' f1 = c • (sg - (1 + sg ⬝ᵥ N) • l f)) ∧ ∀ w, l' f1 ⬝ᵥ x' w ≠ 0 → ∀ k, k ≠ f → 0 < l k ⬝ᵥ (x' w - (l f ⬝ᵥ x' w) • N) := by
  have lK : ∀ v, l f ⬝ᵥ K v = 0 := fun v => by rw [← xe]; exact (ze _).2 ⟨v, rfl⟩
  obtain ⟨c, hc⟩ := P'.kf f1 (sg - (1 + sg ⬝ᵥ N) • l f) fun w hw => by
    obtain ⟨v, rfl⟩ := (ze' w).1 hw
    rw [xe', sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, lK, lN]; simp only [smul_eq_mul]; ring
  have cv : ∀ z, sg ⬝ᵥ z - (1 + sg ⬝ᵥ N) * (l f ⬝ᵥ z) = c * (l' f1 ⬝ᵥ z) := fun z => by
    have := congrArg (· ⬝ᵥ z) hc
    simpa only [sub_dotProduct, smul_dotProduct, smul_eq_mul] using this
  have c0 : 0 < c := by
    have a := cv (x' w0)
    rw [h0, mul_zero, sub_zero] at a
    rw [a] at hs
    exact pos_of_mul_pos_left hs (P'.nn _ _)
  refine ⟨⟨c⁻¹, inv_pos.2 c0, by rw [hc, smul_smul, inv_mul_cancel₀ c0.ne', one_smul]⟩, fun w hw k hk => ?_⟩
  have f1w := pol_pos P' hw
  set t := l f ⬝ᵥ x' w with ht
  set q := x' w - t • N with hq
  have lq : l f ⬝ᵥ q = 0 := by rw [hq, dotProduct_sub, dotProduct_smul, lN, ← ht]; simp
  set s := sg ⬝ᵥ q with hs'
  have st : 0 < s - t := by
    have a := cv (x' w)
    have b : s - t = sg ⬝ᵥ x' w - (1 + sg ⬝ᵥ N) * (l f ⬝ᵥ x' w) := by rw [hs', hq, dotProduct_sub, dotProduct_smul, ← ht]; simp only [smul_eq_mul]; ring
    rw [b, a]; exact mul_pos c0 f1w
  -- the point over q on the top
  have q1 : ∀ k, k ≠ f1 → 0 < l' k ⬝ᵥ (q + s • N) := fun k hk => by
    have : l' k ⬝ᵥ (q + s • N) = l' k ⬝ᵥ x' w + (s - t) * (l' k ⬝ᵥ N) := by
      rw [hq]; simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    rw [this]; exact add_pos_of_nonneg_of_pos (P'.nn _ _) (mul_pos st (ph k hk))
  have q2 : l' f1 ⬝ᵥ (q + s • N) = 0 := by
    have a := cv (q + s • N)
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, lq, lN, ← hs'] at a
    simp only [smul_eq_mul] at a
    have : c * (l' f1 ⬝ᵥ (q + s • N)) = 0 := by rw [← a]; ring
    exact (mul_eq_zero.1 this).resolve_left c0.ne'
  obtain ⟨w1, a1, a2⟩ : ∃ w, l f ⬝ᵥ x w = 0 ∧ l k ⬝ᵥ x w ≠ 0 := by
    by_contra h; push Not at h; exact hk (sub_eq P h)
  obtain ⟨v, rfl⟩ := (ze w1).1 a1
  have kv := pol_pos P a2
  rw [xe] at kv
  obtain ⟨η, η0, hη⟩ := small (ι := {k // k ≠ f1}) (fun k => l' k.1 ⬝ᵥ (q + s • N)) (fun k => l' k.1 ⬝ᵥ x' (e' v)) fun k => q1 k.1 k.2
  obtain ⟨d, d0, hd⟩ := P'.comp (q + s • N - η • x' (e' v)) fun k => by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases h : k = f1
    · rw [h, q2, (ze' _).2 ⟨v, rfl⟩]; simp
    · exact (hη ⟨k, h⟩).2.le
  have z1 : ∀ w, d w * (l' f1 ⬝ᵥ x' w) = 0 := by
    have a : ∑ w, d w * (l' f1 ⬝ᵥ x' w) = 0 := by
      have := congrArg (l' f1 ⬝ᵥ ·) hd
      simp only [dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul, (ze' _).2 ⟨v, rfl⟩, q2] at this
      rw [← this]; simp
    exact fun w => (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (d0 w) (P'.nn _ _)).1 a w (Finset.mem_univ w)
  let κ : EV m := l k - (l k ⬝ᵥ N) • l f
  have κv : ∀ z, κ ⬝ᵥ z = l k ⬝ᵥ z - (l k ⬝ᵥ N) * (l f ⬝ᵥ z) := fun z => by simp only [κ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have κt : ∀ v, κ ⬝ᵥ x' (e' v) = l k ⬝ᵥ K v := fun v => by rw [κv, xe', dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, lK, lN]; simp only [smul_eq_mul]; ring
  have a : 0 ≤ κ ⬝ᵥ (q + s • N - η • x' (e' v)) := by
    rw [hd, dotProduct_sum]
    refine Finset.sum_nonneg fun w _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    rcases mul_eq_zero.1 (z1 w) with h | h
    · rw [h, zero_mul]
    · obtain ⟨v', rfl⟩ := (ze' w).1 h
      rw [κt, ← xe]; exact mul_nonneg (d0 _) (P.nn _ _)
  have b : κ ⬝ᵥ (q + s • N - η • x' (e' v)) = l k ⬝ᵥ q - η * (l k ⬝ᵥ K v) := by
    rw [dotProduct_sub, dotProduct_smul, κt, κv, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, lq, lN]; simp only [smul_eq_mul]; ring
  rw [b] at a
  have := mul_pos η0 kv
  linarith

theorem CV.shr {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {m : ℕ} {a d v : S → EV m} (h1 : CV F a) (h2 : CV F d) (h3 : CV F v) : CV F fun y => sh (a y) (d y) (v y) := h3.add hF (PT4.Jl.CV.smul hF (h1.dot hF h3) h2)

theorem CV.sfr {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {m : ℕ} {a d v : S → EV m} (h1 : CV F a) (h2 : CV F d) (h3 : CV F v) : CV F fun y => sf (a y) (d y) (v y) :=
  (PT4.Jl.CV.smul hF (hF.add _ (cls_one hF) _ (h1.dot hF h2)) h3).sub hF (PT4.Jl.CV.smul hF (h3.dot hF h2) h1)

/-- **LEMMA 6.1** -/
theorem growStep : GrowStep := by
  intro S F hF J _ J2 V U _ _ l g K ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5⟩ D
  classical
  choose sg Wj Φj iW iΦ xj mj Zj eb et f0 f1 N FM Nr lN xb xt mb z0 z1 dj i0 i1 ph using D
  have J1 : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let σ : S → EV 5 := fun y => sgm fun i => l i y
  let p : S → EV 5 := fun y => ∑ w, x y w
  have lr : ∀ j, CV F (l j) := fun j => by have := P.lr (f j); simpa only [q2] using this
  have σr : CV F σ := CV.sum hF lr
  have pr : CV F p := CV.sum hF P.xr
  have lp : ∀ y j, 0 < l j y ⬝ᵥ p y := fun y j => by
    rw [dotProduct_sum, ← q2]
    obtain ⟨w, hw⟩ := (P.pol y).nz (f j)
    exact Finset.sum_pos' (fun w _ => (P.pol y).nn _ _) ⟨w, Finset.mem_univ w, hw⟩
  have σp : ∀ y, 0 ≤ σ y ⬝ᵥ p y := fun y => by
    show 0 ≤ (∑ j, l j y) ⬝ᵥ p y
    rw [sum_dotProduct]; exact Finset.sum_nonneg fun j _ => (lp y j).le
  by_cases neS : IsEmpty S
  · have all : ∀ h : S → ℝ, h ∈ F := fun h => by have e : h = fun _ => 0 := funext fun y => (neS.false y).elim; rw [e]; exact cls_zero hF
    exact ⟨Σ j, V j, J, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 0, fun j w => w.1 = j, fun j v => ⟨j, v⟩, id, ⟨fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun _ _ => all _, fun _ _ => all _⟩,
      fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun j w => ⟨fun h => by obtain ⟨i, v⟩ := w; obtain rfl : i = j := h; exact ⟨v, rfl⟩, fun ⟨v, h⟩ => by rw [h]; rfl⟩,
      fun j a b h => eq_of_heq (Sigma.mk.inj h).2, fun i j n w h h' => n (h.symm.trans h')⟩
  rw [not_isEmpty_iff] at neS
  obtain ⟨y0⟩ := neS
  have fi : Function.Injective f := fun a b h => by
    by_contra n
    obtain ⟨v, hv⟩ := fac_vtx (by norm_num) (P.pol y0) (f a)
    have := (P.tab _ _ _).1 hv
    exact q5 a b n _ this (h ▸ this)
  have f01 : ∀ j, f0 j ≠ f1 j := fun j h => by
    obtain ⟨v, hv⟩ := fac_vtx (by norm_num) ((FM j).pol y0) (f0 j)
    have := ((FM j).tab _ _ _).1 hv
    exact dj j _ this (h ▸ this)
  have ph' : ∀ j y k, k ≠ f1 j → 0 < mj j y k ⬝ᵥ N j y := fun j y k hk => by
    by_cases h : k = f0 j
    · rw [h, mb, lN]; exact one_pos
    · exact ph j y k h hk
  have lK : ∀ y j v, l j y ⬝ᵥ K y j v = 0 := fun y j v => by rw [← q1, ← q2]; exact (P.tab _ _ _).2 ((q3 _ _).2 ⟨v, rfl⟩)
  have lg : ∀ y j v, l j y ⬝ᵥ g y j v = 0 := fun y j v => by rw [show g y j v = xj j y (eb j v) from (xb j y v).symm, ← mb]; exact ((FM j).tab _ _ _).2 ((z0 _ _).2 ⟨v, rfl⟩)
  have R : ∀ y j, (∃ c : ℝ, 0 < c ∧ mj j y (f1 j) = c • (σ y - (1 + σ y ⬝ᵥ N j y) • l j y)) ∧ ∀ w, ¬ Zj j (f1 j) w → ∀ k, k ≠ f j → 0 < m y k ⬝ᵥ (xj j y w - (l j y ⬝ᵥ xj j y w) • N j y) := fun y j => by
    obtain ⟨w0, h0⟩ := fac_vtx (by norm_num) ((FM j).pol y) (f0 j)
    obtain ⟨v, rfl⟩ := (z0 j _).1 (((FM j).tab _ _ _).1 h0)
    have := room (P.pol y) ((FM j).pol y) (f := f j) (f0 := f0 j) (f1 := f1 j) (K := K y j) (e := e j) (e' := et j) (sg := σ y) (N := N j y) (q1 y j) (fun w => (P.tab y _ _).trans (q3 j w)) (xt j y) (fun w => ((FM j).tab y _ _).trans (z1 j w))
      (by rw [mb, q2]) (by rw [q2]; exact lN j y) (ph' j y) (w0 := eb j v) (by rw [q2, ← mb]; exact h0) (by rw [xb]; exact sg j y v)
    rw [q2] at this
    exact ⟨this.1, fun w hw => this.2 w fun h => hw (((FM j).tab _ _ _).1 h)⟩
  -- points z + e s p and the conditions on the small number e
  let zz : S → W ⊕ (Σ j, Wj j) → EV 5 := fun y => Sum.elim (x y) fun w => xj w.1 y w.2 - (l w.1 y ⬝ᵥ xj w.1 y w.2) • N w.1 y
  let ss : S → W ⊕ (Σ j, Wj j) → ℝ := fun y => Sum.elim (fun w => σ y ⬝ᵥ x y w) fun w => l w.1 y ⬝ᵥ xj w.1 y w.2
  let Gd : Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → Prop := Sum.elim (fun k => Sum.elim (fun _ => False) fun w => k ≠ f w.1 ∧ ¬ Zj w.1 (f1 w.1) w.2)
    fun k => Sum.elim (fun w => k.2 ≠ f1 k.1 ∧ ¬ Z (f k.1) w) fun w => w.1 ≠ k.1 ∧ k.2 ≠ f1 k.1 ∧ ¬ Zj w.1 (f1 w.1) w.2
  let av : S → Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → ℝ := fun y k w => Sum.elim (fun k => m y k ⬝ᵥ zz y w) (fun k => (mj k.1 y k.2 ⬝ᵥ N k.1 y) * (l k.1 y ⬝ᵥ zz y w)) k
  let bv : S → Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → ℝ := fun y k w => Sum.elim (fun k => (σ y ⬝ᵥ p y) * (m y k ⬝ᵥ zz y w) + ss y w * (m y k ⬝ᵥ p y) + (-(m y k ⬝ᵥ p y)) * (σ y ⬝ᵥ zz y w))
    (fun k => (l k.1 y ⬝ᵥ p y) * (mj k.1 y k.2 ⬝ᵥ zz y w) + (mj k.1 y k.2 ⬝ᵥ N k.1 y) * (ss y w * (l k.1 y ⬝ᵥ p y)) + (-(mj k.1 y k.2 ⬝ᵥ p y)) * (l k.1 y ⬝ᵥ zz y w)) k
  have zr : ∀ w, CV F fun y => zz y w := by
    rintro (w | w)
    · exact P.xr w
    · exact ((FM w.1).xr w.2).sub hF (PT4.Jl.CV.smul hF ((lr w.1).dot hF ((FM w.1).xr w.2)) (Nr w.1))
  have sr : ∀ w, (fun y => ss y w) ∈ F := by
    rintro (w | w)
    · exact σr.dot hF (P.xr w)
    · exact (lr w.1).dot hF ((FM w.1).xr w.2)
  have ar : ∀ k w, (fun y => av y k w) ∈ F := by
    rintro (k | k) w
    · exact (P.lr k).dot hF (zr w)
    · exact hF.mul _ (((FM k.1).lr k.2).dot hF (Nr k.1)) _ ((lr k.1).dot hF (zr w))
  have br : ∀ k w, (fun y => bv y k w) ∈ F := by
    rintro (k | k) w
    · exact hF.add _ (hF.add _ (hF.mul _ (σr.dot hF pr) _ ((P.lr k).dot hF (zr w))) _ (hF.mul _ (sr w) _ ((P.lr k).dot hF pr))) _ (hF.mul _ (cls_neg hF ((P.lr k).dot hF pr)) _ (σr.dot hF (zr w)))
    · exact hF.add _ (hF.add _ (hF.mul _ ((lr k.1).dot hF pr) _ (((FM k.1).lr k.2).dot hF (zr w))) _ (hF.mul _ (((FM k.1).lr k.2).dot hF (Nr k.1)) _ (hF.mul _ (sr w) _ ((lr k.1).dot hF pr)))) _
        (hF.mul _ (cls_neg hF (((FM k.1).lr k.2).dot hF pr)) _ ((lr k.1).dot hF (zr w)))
  have a0 : ∀ y k w, Gd k w → 0 < av y k w := by
    rintro y (k | k) (w | w) h
    · exact h.elim
    · exact (R y w.1).2 w.2 h.2 k h.1
    · refine mul_pos (ph' _ y _ h.1) ?_
      show 0 < l k.1 y ⬝ᵥ x y w
      rw [← q2]; exact pol_pos (P.pol y) fun q => h.2 ((P.tab _ _ _).1 q)
    · refine mul_pos (ph' _ y _ h.2.1) ?_
      show 0 < l k.1 y ⬝ᵥ _
      rw [← q2]; exact (R y w.1).2 w.2 h.2.2 _ fun q => h.1 (fi q).symm
  obtain ⟨M, MF, M0, hM⟩ := big hF (ι := {r : (Φ ⊕ (Σ j, Φj j)) × (W ⊕ (Σ j, Wj j)) // Gd r.1 r.2}) (a := fun y r => bv y r.1.1 r.1.2) (b := fun y r => av y r.1.1 r.1.2) (fun r => br _ _) (fun r => ar _ _) fun y r => a0 y _ _ r.2
  let ε : S → ℝ := fun y => (M y)⁻¹
  have ε0 : ∀ y, 0 < ε y := fun y => inv_pos.2 (M0 y)
  have εr : ε ∈ F := hF.inv _ MF fun y => (M0 y).ne'
  have cond : ∀ y k w, Gd k w → 0 < av y k w + ε y * bv y k w := fun y k w h => by
    have h1 := mul_pos (ε0 y) (hM y ⟨(k, w), h⟩)
    have h2 : ε y * M y = 1 := inv_mul_cancel₀ (M0 y).ne'
    have h3 : ε y * (bv y k w + M y * av y k w) = av y k w + ε y * bv y k w := by linear_combination (av y k w) * h2
    rw [← h3]; exact h1
  -- the moved polytope and the moved slabs
  let X' : S → W → EV 5 := fun y w => sh (σ y) (ε y • p y) (x y w)
  let M' : S → Φ → EV 5 := fun y k => sf (σ y) (ε y • p y) (m y k)
  let u : S → ∀ j, Wj j → EV 5 := fun y j w => sh (l j y) (ε y • p y - N j y) (xj j y w)
  let n : S → ∀ j, Φj j → EV 5 := fun y j k => sf (l j y) (ε y • p y - N j y) (mj j y k)
  have k1 : ∀ y, 0 < 1 + σ y ⬝ᵥ (ε y • p y) := fun y => by
    rw [dotProduct_smul, smul_eq_mul]; have := mul_nonneg (ε0 y).le (σp y); linarith
  have k2e : ∀ y j, 1 + l j y ⬝ᵥ (ε y • p y - N j y) = ε y * (l j y ⬝ᵥ p y) := fun y j => by rw [dotProduct_sub, dotProduct_smul, lN, smul_eq_mul]; ring
  have k2 : ∀ y j, 0 < 1 + l j y ⬝ᵥ (ε y • p y - N j y) := fun y j => by rw [k2e]; exact mul_pos (ε0 y) (lp y j)
  have PX : ∀ y, Pol (X' y) (M' y) := fun y => pol_sh (P.pol y) (k1 y)
  have PY : ∀ y j, Pol (u y j) (n y j) := fun y j => pol_sh ((FM j).pol y) (k2 y j)
  have eX : ∀ y w, xA (X' y) (u y) w = zz y w + (ε y * ss y w) • p y := by
    rintro y (w | w)
    · show sh _ _ _ = _
      simp only [sh, smul_smul, zz, ss, Sum.elim_inl]; rw [mul_comm]
    · show sh _ _ _ = _
      simp only [sh, smul_sub, smul_smul, zz, ss, Sum.elim_inr]; rw [mul_comm]; abel
  have key : ∀ y k w, lA (M' y) (n y) k ⬝ᵥ xA (X' y) (u y) w = av y k w + ε y * bv y k w := by
    rintro y (k | k) w
    · rw [eX]
      show sf _ _ _ ⬝ᵥ _ = _
      simp only [sf, av, bv, Sum.elim_inl, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    · rw [eX]
      show sf _ _ _ ⬝ᵥ _ = _
      simp only [sf, k2e]
      simp only [av, bv, Sum.elim_inr, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have pos : ∀ y k w, Gd k w → 0 < lA (M' y) (n y) k ⬝ᵥ xA (X' y) (u y) w := fun y k w h => by rw [key]; exact cond y k w h
  have tX : ∀ y k w, M' y k ⬝ᵥ X' y w = 0 ↔ Z k w := fun y k w => by
    show sf _ _ _ ⬝ᵥ sh _ _ _ = 0 ↔ _
    rw [sh_dot, mul_eq_zero, or_iff_right (k1 y).ne']; exact P.tab y k w
  have tY : ∀ y j k w, n y j k ⬝ᵥ u y j w = 0 ↔ Zj j k w := fun y j k w => by
    show sf _ _ _ ⬝ᵥ sh _ _ _ = 0 ↔ _
    rw [sh_dot, mul_eq_zero, or_iff_right (k2 y j).ne']; exact (FM j).tab y k w
  have mt : ∀ y j v, X' y (e j v) = u y j (et j v) := fun y j v => by
    show sh _ _ _ = sh _ _ _
    rw [q1, xt]
    show sh _ _ _ = sh _ _ (K y j v + (σ y ⬝ᵥ K y j v) • N j y)
    simp only [sh]
    rw [dotProduct_add, dotProduct_smul, lK, lN, zero_add, smul_eq_mul, mul_one, smul_sub]; abel
  have hf : ∀ y j, ∃ r : ℝ, 0 < r ∧ n y j (f1 j) = -(r • M' y (f j)) := fun y j => by
    obtain ⟨c, c0, hc⟩ := (R y j).1
    refine ⟨c, c0, ?_⟩
    show sf _ _ _ = -(c • sf _ _ _)
    rw [hc, q2]
    funext i
    simp only [sf, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_smul, lN]; ring
  -- the names
  let W2 := W ⊕ {w : Σ j, Wj j // ¬ Zj w.1 (f1 w.1) w.2}
  let Φ2 := {k : Φ // ∀ j, k ≠ f j} ⊕ {k : Σ j, Φj j // k.2 ≠ f1 k.1}
  let ix : W2 → W ⊕ (Σ j, Wj j) := Sum.elim Sum.inl fun w => Sum.inr w.1
  let iy : Φ2 → Φ ⊕ (Σ j, Φj j) := Sum.elim (fun k => Sum.inl k.1) fun k => Sum.inr k.1
  let Z2 : Φ2 → W2 → Prop := Sum.elim (fun k => Sum.elim (fun w => Z k.1 w) fun _ => False) fun k => Sum.elim (fun w => ∃ v, w = e k.1.1 v ∧ Zj k.1.1 k.1.2 (et k.1.1 v)) fun w => ∃ w0, w.1 = ⟨k.1.1, w0⟩ ∧ Zj k.1.1 k.1.2 w0
  have PG : ∀ y, Pol (fun w : W2 => xA (X' y) (u y) (ix w)) fun k : Φ2 => lA (M' y) (n y) (iy k) := fun y => by
    let _ : Fintype {w // pV (W := W) (u y) (n y) f1 Finset.univ w} := Fintype.ofFinite _
    let _ : Fintype {k // pF (Φ := Φ) f f1 Finset.univ k} := Fintype.ofFinite _
    have G := multi_glue (f := f) (t := f1) (by norm_num) (PX y) (PY y) fi (hf y) (fun j w hw => ?_) (fun j w' hw => ?_) (fun j k hk w hw => ?_) (fun j k hk w hw => ?_) (fun i j hij k hk w hw => ?_) Finset.univ inferInstance inferInstance
    · refine pol_via G (fun w => match w with | ⟨.inl w, _⟩ => .inl w | ⟨.inr w, h⟩ => .inr ⟨w, fun q => h.2 ((tY y _ _ _).2 q)⟩) ⟨?_, ?_⟩ (fun k => match k with | ⟨.inl k, h⟩ => .inl ⟨k, fun j => h j (Finset.mem_univ j)⟩ | ⟨.inr k, h⟩ => .inr ⟨k, h.2⟩) ⟨?_, ?_⟩ ?_ ?_
      · rintro ⟨w | w, h⟩ ⟨w' | w', h'⟩ q
        · obtain rfl := Sum.inl.inj q; rfl
        · cases q
        · cases q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inr.inj q); rfl
      · rintro (w | w)
        exacts [⟨⟨.inl w, trivial⟩, rfl⟩, ⟨⟨.inr w.1, Finset.mem_univ _, fun q => w.2 ((tY y _ _ _).1 q)⟩, rfl⟩]
      · rintro ⟨w | w, h⟩ ⟨w' | w', h'⟩ q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inl.inj q); rfl
        · cases q
        · cases q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inr.inj q); rfl
      · rintro (w | w)
        exacts [⟨⟨.inl w.1, fun j _ => w.2 j⟩, rfl⟩, ⟨⟨.inr w.1, Finset.mem_univ _, w.2⟩, rfl⟩]
      · rintro ⟨w | w, h⟩ <;> rfl
      · rintro ⟨w | w, h⟩ <;> rfl
    · obtain ⟨v, rfl⟩ := (q3 j w).1 ((tX y _ _).1 hw)
      exact ⟨et j v, (tY y _ _ _).2 ((z1 _ _).2 ⟨v, rfl⟩), mt y j v⟩
    · obtain ⟨v, rfl⟩ := (z1 j w').1 ((tY y _ _ _).1 hw)
      exact ⟨e j v, (tX y _ _).2 ((q3 _ _).2 ⟨v, rfl⟩), (mt y j v).symm⟩
    · exact pos y (.inl k) (.inr ⟨j, w⟩) ⟨hk, fun q => hw ((tY y _ _ _).2 q)⟩
    · exact pos y (.inr ⟨j, k⟩) (.inl w) ⟨hk, fun q => hw ((tX y _ _).2 q)⟩
    · exact pos y (.inr ⟨j, k⟩) (.inr ⟨i, w⟩) ⟨hij, hk, fun q => hw ((tY y _ _ _).2 q)⟩
  have e2 : ∀ j v, ¬ Zj j (f1 j) (eb j v) := fun j v => dj j _ ((z0 j _).2 ⟨v, rfl⟩)
  have c3 : ∀ j (w : W2), Z2 (.inr ⟨⟨j, f0 j⟩, f01 j⟩) w ↔ ∃ v, w = .inr ⟨⟨j, eb j v⟩, e2 j v⟩ := by
    rintro j (w | w)
    · refine iff_of_false ?_ (by simp)
      rintro ⟨v, -, h⟩
      exact dj j _ h ((z1 j _).2 ⟨v, rfl⟩)
    · constructor
      · rintro ⟨w0, h, h'⟩
        obtain ⟨v, rfl⟩ := (z0 j w0).1 h'
        exact ⟨v, congrArg Sum.inr (Subtype.ext h)⟩
      · rintro ⟨v, h⟩
        exact ⟨eb j v, congrArg Subtype.val (Sum.inr.inj h), (z0 j _).2 ⟨v, rfl⟩⟩
  refine ⟨W2, Φ2, inferInstance, inferInstance, fun y w => xA (X' y) (u y) (ix w), fun y k => lA (M' y) (n y) (iy k), Z2, fun j v => .inr ⟨⟨j, eb j v⟩, e2 j v⟩, fun j => .inr ⟨⟨j, f0 j⟩, f01 j⟩, ⟨PG, ?_, ?_, ?_⟩, ?_, ?_, c3, ?_, ?_⟩
  · rintro y (k | k) (w | w)
    · exact tX y _ _
    · exact iff_of_false (pos y (.inl k.1) (.inr w.1) ⟨k.2 _, w.2⟩).ne' not_false
    · by_cases h : Z (f k.1.1) w
      · obtain ⟨v, rfl⟩ := (q3 _ w).1 h
        show n y k.1.1 k.1.2 ⬝ᵥ X' y _ = 0 ↔ ∃ v', _ ∧ _
        rw [mt, tY]
        exact ⟨fun q => ⟨v, rfl, q⟩, fun ⟨v', a, b⟩ => by rw [q4 _ a]; exact b⟩
      · exact iff_of_false (pos y (.inr k.1) (.inl w) ⟨k.2, h⟩).ne' fun ⟨v, a, _⟩ => h ((q3 _ _).2 ⟨v, a⟩)
    · by_cases h : w.1.1 = k.1.1
      · obtain ⟨⟨i, w⟩, h1⟩ := w
        obtain ⟨⟨j, k⟩, h2⟩ := k
        obtain rfl : i = j := h
        show n y i k ⬝ᵥ u y i w = 0 ↔ ∃ w0, (⟨i, w⟩ : Σ j, Wj j) = ⟨i, w0⟩ ∧ _
        rw [tY]
        exact ⟨fun q => ⟨w, rfl, q⟩, fun ⟨w0, a, b⟩ => by rw [eq_of_heq (Sigma.mk.inj a).2]; exact b⟩
      · exact iff_of_false (pos y (.inr k.1) (.inr w.1) ⟨h, k.2, w.2⟩).ne' fun ⟨w0, a, _⟩ => h (congrArg Sigma.fst a)
  · have pe : CV F fun y => ε y • p y := PT4.Jl.CV.smul hF εr pr
    rintro (w | w)
    · exact CV.shr hF σr pe (P.xr w)
    · exact CV.shr hF (lr _) (pe.sub hF (Nr _)) ((FM _).xr _)
  · have pe : CV F fun y => ε y • p y := PT4.Jl.CV.smul hF εr pr
    rintro (k | k)
    · exact CV.sfr hF σr pe (P.lr _)
    · exact CV.sfr hF (lr _) (pe.sub hF (Nr _)) ((FM _).lr _)
  · intro y j v
    show sh _ _ _ = _
    rw [xb]; simp only [sh, lg, zero_smul, add_zero]
  · intro y j
    show sf _ _ _ = _
    rw [mb]; simp only [sf]; rw [← sub_smul]; simp
  · intro j a b h
    have := congrArg Subtype.val (Sum.inr.inj h)
    exact i0 j (eq_of_heq (Sigma.mk.inj this).2)
  · intro i j ij w h h'
    obtain ⟨v, rfl⟩ := (c3 i w).1 h
    obtain ⟨v', h2⟩ := (c3 j _).1 h'
    exact ij (congrArg Sigma.fst (congrArg Subtype.val (Sum.inr.inj h2)))

end PT4.Jp

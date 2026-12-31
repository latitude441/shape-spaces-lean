/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Rank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
FROM THE THIN FAMILY TO A FULL NEIGHBOURHOOD, in R^μ, in the words of an abstract window.
WORDS. o = the constant function 1; h0 = the direction of the thin family; pins pn j Z (a form for each height Z), ht j g = the height at which g is 0 at the pin j; q j = the vector that the pin serves; core k H = the vectors of the window (sides, caps), functions of the heights H; T j k = the zeros of the pin j on the core. `cA` = the vectors w f of the facet and one further vector `gA` for each form P e; `lA` = the whole list, with the heights of its own vectors.
Let n be extreme at P1 with the zeros A. By `loc` the core vectors in A use the height of one pin j0. For P near P1 let R be the member of the thin family through P - c(P1') h0. It differs from P by multiples of h0, so it has the same w f. If j0 serves a further vector g_e, move G e along one core vector D that is 0 at the pin j0 (there P1 e > 0, so the pin sees the move): the height of j0 becomes the same. So A without the further vectors is one list in both, and its rank is that at P1. At most one further vector g_e is in A (`apart`). If the others have a rank < μ - 1: done. If not, n is 0 at g_e(G) for all G near G1 e that keep the height of a pin j of e; the differences are all vectors D with P1 e . D = 0 and pin j . D = 0, so n = al P1 e + be pin j (`span2`). al >= 0 at a core zero of the pin j, be >= 0 at a vertex on P1 e. If both are > 0 the pin is 0 at all zeros of n, so it is a multiple of n: false at the core zero of the pin. So n is P1 e or the pin, which have constant zeros.

Notes on the statements. All hypotheses are at one point (P1, G1) or near it; c is any function that is continuous at P1'. No cited theorem.

=== STATEMENTS
* thin : An abstract window over a star in R^m. The lists of vectors belong to forms P; the thin family is the set of the P P = R + c(R) h0. Suppose that near P1 all lists of the thin family have the same independent subsets, and that the named conditions on pins, heights and further vectors hold at P1. Then for all P near P1, also outside of the thin family, and for each extreme form of the list at P1, some form, not 0, is 0 at the list of P on the same names (`thin`). With `lc` the lists have the same faces.
-/

/-! # Facet every dimension: thin

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

variable {μ : ℕ} {I V K J : Type}

noncomputable def cA (o : EV μ) (w : V → EV μ) (P G : I → EV μ) : V ⊕ I → EV μ := Sum.elim w fun e => gA o (P e) (G e)

def hA (ht : J → EV μ → ℝ) (q : J → V ⊕ I) (g : V ⊕ I → EV μ) (j : J) : ℝ := ht j (g (q j))

def lA (ht : J → EV μ → ℝ) (q : J → V ⊕ I) (core : K → (J → ℝ) → EV μ) (g : V ⊕ I → EV μ) : K ⊕ (V ⊕ I) → EV μ := Sum.elim (fun k => core k (hA ht q g)) g

def thA (h0 : EV μ) (c : (I → EV μ) → I → ℝ) (P : I → EV μ) : I → EV μ := fun e => P e + c P e • h0

/-- the window as a function of the heights -/
structure Abs (o b : EV μ) (pn : J → ℝ → EV μ) (ht : J → EV μ → ℝ) (core : K → (J → ℝ) → EV μ) : Prop where
  po : ∀ j Z, pn j Z ⬝ᵥ o = 1
  pc : ∀ j, Continuous (pn j)
  hi : ∀ j g Z, 0 < b ⬝ᵥ g → (ht j g = Z ↔ pn j Z ⬝ᵥ g = 0)
  hc : ∀ j g, 0 < b ⬝ᵥ g → ContinuousAt (ht j) g
  cc : ∀ k, Continuous (core k)

/-- the signs of the pins at the vectors g and at the core with the heights of g -/
structure PT (b : EV μ) (pn : J → ℝ → EV μ) (ht : J → EV μ → ℝ) (core : K → (J → ℝ) → EV μ) (q : J → V ⊕ I) (T : J → K → Prop) (g : V ⊕ I → EV μ) : Prop where
  b0 : ∀ j, 0 < b ⬝ᵥ g (q j)
  k : ∀ j k, 0 ≤ pn j (hA ht q g j) ⬝ᵥ core k (hA ht q g) ∧ (pn j (hA ht q g j) ⬝ᵥ core k (hA ht q g) = 0 ↔ T j k)
  c : ∀ j c, 0 ≤ pn j (hA ht q g j) ⬝ᵥ g c ∧ (pn j (hA ht q g j) ⬝ᵥ g c = 0 ↔ c = q j)

theorem thin [Finite I] [Finite V] [Finite K] {o b h0 : EV μ} {pn : J → ℝ → EV μ} {ht : J → EV μ → ℝ} {core : K → (J → ℝ) → EV μ} {q : J → V ⊕ I} {T : J → K → Prop}
    (Ab : Abs o b pn ht core) (Tn : ∀ j, ∃ k, T j k) (sur : ∀ c, ∃ j, q j = c)
    {wf : (I → EV μ) → V → EV μ} {c : (I → EV μ) → I → ℝ} {P1' P1 : I → EV μ} {G1 : I → EV μ} (hP1 : thA h0 c P1' = P1)
    (wmod : ∀ (P : I → EV μ) (d : I → ℝ), wf (fun e => P e + d e • h0) = wf P) (hw : ContinuousAt wf P1) (hc : ContinuousAt c P1')
    (good : ∀ᶠ g in 𝓝 (cA o (wf P1) P1 G1), PT b pn ht core q T g) (pos : ∀ e, 0 < P1 e ⬝ᵥ o)
    (cpos : ∀ e k, 0 < P1 e ⬝ᵥ core k (hA ht q (cA o (wf P1) P1 G1)))
    (loc : ∀ n : EV μ, n ≠ 0 → (∀ v, 0 ≤ n ⬝ᵥ lA ht q core (cA o (wf P1) P1 G1) v) → ∃ j0, ∀ k, n ⬝ᵥ core k (hA ht q (cA o (wf P1) P1 G1)) = 0 → ∀ H H' : J → ℝ, H j0 = H' j0 → core k H = core k H')
    (wn : ∀ e f, 0 ≤ P1 e ⬝ᵥ wf P1 f) (gn : ∀ e e', e' ≠ e → 0 < P1 e ⬝ᵥ gA o (P1 e') (G1 e')) (ex : ∀ e, ∃ f, P1 e ⬝ᵥ wf P1 f = 0)
    (per : ∀ᶠ P in 𝓝 P1, ∀ e f, P1 e ⬝ᵥ wf P1 f = 0 → P e ⬝ᵥ wf P f = 0)
    (apart : ∀ n : EV μ, n ≠ 0 → (∀ v, 0 ≤ n ⬝ᵥ lA ht q core (cA o (wf P1) P1 G1) v) → ∀ e e', n ⬝ᵥ gA o (P1 e) (G1 e) = 0 → n ⬝ᵥ gA o (P1 e') (G1 e') = 0 → e = e')
    (mat : ∀ᶠ x : (I → EV μ) × (I → EV μ) in 𝓝 (P1', G1), ∀ A : Set (K ⊕ (V ⊕ I)),
      LinearIndependent ℝ (fun a : A => lA ht q core (cA o (wf (thA h0 c x.1)) (thA h0 c x.1) x.2) a) ↔ LinearIndependent ℝ (fun a : A => lA ht q core (cA o (wf P1) P1 G1) a)) :
    ∀ᶠ P in 𝓝 P1, ∀ n, Extr (lA ht q core (cA o (wf P1) P1 G1)) n → ∃ n' : EV μ, n' ≠ 0 ∧ ∀ v, n ⬝ᵥ lA ht q core (cA o (wf P1) P1 G1) v = 0 → n' ⬝ᵥ lA ht q core (cA o (wf P) P G1) v = 0 := by
  classical
  set g1 := cA o (wf P1) P1 G1 with hg1
  set x1 := lA ht q core g1 with hx1
  suffices H : ∀ A : Set (K ⊕ (V ⊕ I)), ∀ᶠ P in 𝓝 P1, (∃ n, Extr x1 n ∧ A = {v | n ⬝ᵥ x1 v = 0}) → ∃ n' : EV μ, n' ≠ 0 ∧ ∀ v ∈ A, n' ⬝ᵥ lA ht q core (cA o (wf P) P G1) v = 0 by
    filter_upwards [eventually_all.2 H] with P h n hn
    exact h _ ⟨n, hn, rfl⟩
  intro A
  by_cases k : ∃ n, Extr x1 n ∧ A = {v | n ⬝ᵥ x1 v = 0}
  swap; · exact Eventually.of_forall fun P h => absurd h k
  obtain ⟨n, ⟨n0, nn, nx⟩, hA'⟩ := k
  refine Eventually.mono ?_ fun P h _ => h
  have memA : ∀ v, v ∈ A ↔ n ⬝ᵥ x1 v = 0 := fun v => by rw [hA']; rfl
  have tab := good.self_of_nhds
  obtain ⟨j0, hj0⟩ := loc n n0 nn
  have hj0 : ∀ k, (Sum.inl k : K ⊕ (V ⊕ I)) ∈ A → ∀ H H' : J → ℝ, H j0 = H' j0 → core k H = core k H' := fun k hk => hj0 k ((memA _).1 hk)
  let gn' : I → K ⊕ (V ⊕ I) := fun e => .inr (.inr e)
  obtain ⟨k0, hk0⟩ := Tn j0
  obtain ⟨D0, hD0⟩ : ∃ D0, D0 = core k0 (hA ht q g1) := ⟨_, rfl⟩
  have D00 : pn j0 (hA ht q g1 j0) ⬝ᵥ D0 = 0 := by rw [hD0]; exact (tab.k j0 k0).2.2 hk0
  have D0p : ∀ e, 0 < P1 e ⬝ᵥ D0 := fun e => by rw [hD0]; exact cpos e k0
  -- the member of the thin family
  let Q : (I → EV μ) → I → EV μ := fun P e => P e + (-c P1' e) • h0
  let R : (I → EV μ) → I → EV μ := fun P => thA h0 c (Q P)
  let y : (I → EV μ) → I → EV μ := fun P e => pn j0 (ht j0 (gA o (P e) (G1 e)))
  let t : (I → EV μ) → I → ℝ := fun P e => -(y P e ⬝ᵥ gA o (R P e) (G1 e)) / (y P e ⬝ᵥ gA o (R P e) D0)
  let S : (I → EV μ) → I → EV μ := fun P e => if q j0 = .inr e then G1 e + t P e • D0 else G1 e
  have Q1 : Q P1 = P1' := by
    funext e; show P1 e + _ = _
    rw [← hP1]; show P1' e + c P1' e • h0 + _ = _
    rw [neg_smul, add_neg_cancel_right]
  have R1 : R P1 = P1 := by show thA h0 c (Q P1) = P1; rw [Q1, hP1]
  have y1 : ∀ e, q j0 = .inr e → y P1 e = pn j0 (hA ht q g1 j0) := fun e he => by
    show pn j0 (ht j0 _) = pn j0 (ht j0 (g1 (q j0))); rw [he]; rfl
  have yD : ∀ e, q j0 = .inr e → y P1 e ⬝ᵥ gA o (R P1 e) D0 ≠ 0 := fun e he => by
    rw [y1 e he, R1]; unfold gA
    rw [dotProduct_sub, D00, dotProduct_smul, Ab.po, smul_eq_mul, mul_one, zero_sub, neg_ne_zero]
    exact (div_pos (D0p e) (pos e)).ne'
  have yG : ∀ e, q j0 = .inr e → y P1 e ⬝ᵥ gA o (R P1 e) (G1 e) = 0 := fun e he => by
    rw [y1 e he, R1]
    have := (tab.c j0 (.inr e)).2.2 he.symm
    exact this
  have S1 : S P1 = G1 := by
    funext e
    show (if _ then _ else _) = _
    split_ifs with he
    · show G1 e + (-(y P1 e ⬝ᵥ gA o (R P1 e) (G1 e)) / _) • D0 = _
      rw [yG e he, neg_zero, zero_div, zero_smul, add_zero]
    · rfl
  have cQ : ContinuousAt Q P1 := by
    have : Continuous Q := by show Continuous fun (P : I → EV μ) e => P e + (-c P1' e) • h0; fun_prop
    exact this.continuousAt
  have cR : ContinuousAt R P1 := by
    have h1 : ContinuousAt (fun P => c (Q P)) P1 := ContinuousAt.comp (g := c) (by rw [Q1]; exact hc) cQ
    refine continuousAt_pi.2 fun e => ?_
    exact ((continuousAt_pi.1 cQ) e).add (((continuousAt_pi.1 h1) e).smul continuousAt_const)
  have cP : ∀ e, ContinuousAt (fun P : I → EV μ => P e) P1 := fun e => (continuous_apply e).continuousAt
  have be0 : ∀ e, q j0 = .inr e → 0 < b ⬝ᵥ gA o (P1 e) (G1 e) := fun e he => by have := tab.b0 j0; rw [he] at this; exact this
  have cy : ∀ e, q j0 = .inr e → ContinuousAt (fun P => y P e) P1 := fun e he => by
    have a : ContinuousAt (fun P : I → EV μ => gA o (P e) (G1 e)) P1 := gA_at (cP e) continuousAt_const (pos e).ne'
    have b' : ContinuousAt (fun P : I → EV μ => ht j0 (gA o (P e) (G1 e))) P1 := ContinuousAt.comp (g := ht j0) (Ab.hc j0 _ (be0 e he)) a
    exact (Ab.pc j0).continuousAt.comp b'
  have cRe : ∀ e, ContinuousAt (fun P => R P e) P1 := fun e => (continuousAt_pi.1 cR) e
  have Rpos : ∀ e, R P1 e ⬝ᵥ o ≠ 0 := fun e => by rw [R1]; exact (pos e).ne'
  have cyD : ∀ e, q j0 = .inr e → ContinuousAt (fun P => y P e ⬝ᵥ gA o (R P e) D0) P1 := fun e he => dot_at (cy e he) (gA_at (cRe e) continuousAt_const (Rpos e))
  have cS : ContinuousAt S P1 := by
    refine continuousAt_pi.2 fun e => ?_
    show ContinuousAt (fun P => if q j0 = .inr e then G1 e + t P e • D0 else G1 e) P1
    split_ifs with he
    · exact continuousAt_const.add ((((dot_at (cy e he) (gA_at (cRe e) continuousAt_const (Rpos e))).neg).div (cyD e he) (yD e he)).smul continuousAt_const)
    · exact continuousAt_const
  have cSe : ∀ e, ContinuousAt (fun P => S P e) P1 := fun e => (continuousAt_pi.1 cS) e
  have wR : ∀ P, wf (R P) = wf P := fun P => by
    have : R P = fun e => P e + (-c P1' e + c (Q P) e) • h0 := by
      funext e; show P e + (-c P1' e) • h0 + c (Q P) e • h0 = _
      rw [add_smul, add_assoc]
    rw [this, wmod]
  have evm : ∀ᶠ P in 𝓝 P1, ∀ A : Set (K ⊕ (V ⊕ I)), LinearIndependent ℝ (fun a : A => lA ht q core (cA o (wf (R P)) (R P) (S P)) a) ↔ LinearIndependent ℝ (fun a : A => x1 a) := by
    have t : Tendsto (fun P => (Q P, S P)) (𝓝 P1) (𝓝 (P1', G1)) := by
      have := cQ.prodMk cS
      unfold ContinuousAt at this
      simp only [Q1, S1] at this
      exact this
    exact t.eventually mat
  -- the height of the pin j0 is the same
  have hgt : ∀ᶠ P in 𝓝 P1, ∀ e, q j0 = .inr e → ht j0 (gA o (R P e) (S P e)) = ht j0 (gA o (P e) (G1 e)) := eventually_all.2 fun e => by
    by_cases he : q j0 = .inr e
    swap; · exact Eventually.of_forall fun P h => absurd h he
    have e1 : ∀ᶠ P in 𝓝 P1, 0 < b ⬝ᵥ gA o (R P e) (S P e) := by
      refine (dot_at (continuousAt_const (y := b)) (gA_at (cRe e) (cSe e) (Rpos e))).eventually (lt_mem_nhds ?_)
      show 0 < b ⬝ᵥ gA o (R P1 e) (S P1 e)
      rw [R1, S1]; exact be0 e he
    filter_upwards [e1, (cyD e he).eventually (isOpen_ne.mem_nhds (yD e he))] with P h1 h2 _
    refine (Ab.hi j0 _ _ h1).2 ?_
    show y P e ⬝ᵥ gA o (R P e) (S P e) = 0
    have : S P e = G1 e + t P e • D0 := ite_eq_left he
    rw [this, gA_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    show _ + -(_) / _ * _ = 0
    rw [div_mul_cancel₀ _ h2, add_neg_cancel]
  -- the lists agree without the further vectors
  have agree : ∀ᶠ P in 𝓝 P1, ∀ v ∈ A, (∀ e, v ≠ gn' e) → lA ht q core (cA o (wf P) P G1) v = lA ht q core (cA o (wf (R P)) (R P) (S P)) v := by
    filter_upwards [hgt] with P hR v hv ne
    rcases v with k | f | e
    · refine hj0 k hv _ _ ?_
      show ht j0 (cA o (wf P) P G1 (q j0)) = ht j0 (cA o (wf (R P)) (R P) (S P) (q j0))
      rcases hq : q j0 with f | e
      · show ht j0 (wf P f) = ht j0 (wf (R P) f); rw [wR]
      · exact (hR e hq).symm
    · show wf P f = wf (R P) f; rw [wR]
    · exact absurd rfl (ne e)
  have rkA := rk_of_kill n0 fun a ha => (memA a).1 ha
  by_cases hg : ∃ e, gn' e ∈ A
  swap
  · -- no further vector
    push Not at hg
    filter_upwards [evm, agree] with P h1 h2
    refine kill ?_
    rw [Set.image_congr fun v hv => h2 v hv fun e he => hg e (he ▸ hv), rk_eq h1]
    exact rkA
  obtain ⟨e, he⟩ := hg
  have he0 : n ⬝ᵥ gA o (P1 e) (G1 e) = 0 := (memA _).1 he
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = A \ {gn' e} := ⟨_, rfl⟩
  have sub1 : A1 ⊆ A := by rw [hA1]; exact Set.diff_subset
  have ins : A = insert (gn' e) A1 := by rw [hA1, Set.insert_diff_singleton, Set.insert_eq_of_mem he]
  have no1 : ∀ v ∈ A1, ∀ e', v ≠ gn' e' := fun v hv e' h => by
    have a : gn' e' ∈ A := h ▸ sub1 hv
    have := apart n n0 nn e e' he0 ((memA _).1 a)
    subst this
    rw [hA1] at hv; exact hv.2 h
  by_cases rk : finrank ℝ (Submodule.span ℝ (x1 '' A1)) + 1 < μ
  · filter_upwards [evm, agree] with P h1 h2
    refine kill ?_
    rw [ins]
    refine (rk_insert _ _ _).trans_lt ?_
    rw [Set.image_congr fun v hv => h2 v (sub1 hv) (no1 v hv), rk_eq h1]
    exact rk
  -- a pin of e that keeps the seen height
  obtain ⟨j, hj, jj⟩ : ∃ j, q j = .inr e ∧ (q j0 = .inr e → j = j0) := by
    by_cases k : q j0 = .inr e
    · exact ⟨j0, k, fun _ => rfl⟩
    · obtain ⟨j, h⟩ := sur (.inr e); exact ⟨j, h, fun h => absurd h k⟩
  obtain ⟨pin, hpin⟩ : ∃ pin, pin = pn j (hA ht q g1 j) := ⟨_, rfl⟩
  have pin0 : pin ⬝ᵥ gA o (P1 e) (G1 e) = 0 := by rw [hpin]; exact (tab.c j (.inr e)).2.2 hj.symm
  have bj0 : 0 < b ⬝ᵥ gA o (P1 e) (G1 e) := by have := tab.b0 j; rw [hj] at this; exact this
  have htj : ht j (gA o (P1 e) (G1 e)) = hA ht q g1 j := by show _ = ht j (g1 (q j)); rw [hj]; rfl
  have move : ∀ D : EV μ, P1 e ⬝ᵥ D = 0 → pin ⬝ᵥ D = 0 → n ⬝ᵥ D = 0 := by
    intro D hD hD'
    let Gs : ℝ → I → EV μ := fun s => Function.update G1 e (G1 e + s • D)
    have cG : Continuous Gs := continuous_const.update e (by fun_prop)
    have t : Tendsto (fun s => (P1', Gs s)) (𝓝[≠] (0 : ℝ)) (𝓝 (P1', G1)) := by
      have := (continuous_const (y := P1')).prodMk cG
      have := this.tendsto 0
      have g0 : Gs 0 = G1 := by simp [Gs]
      rw [g0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have bs : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < b ⬝ᵥ (gA o (P1 e) (G1 e) + s • D) := nhdsWithin_le_nhds (by
      have cn : ContinuousAt (fun s : ℝ => b ⬝ᵥ (gA o (P1 e) (G1 e) + s • D)) 0 := dot_at continuousAt_const (by fun_prop)
      refine cn.eventually (lt_mem_nhds ?_)
      show 0 < b ⬝ᵥ (gA o (P1 e) (G1 e) + (0 : ℝ) • D)
      rw [zero_smul, add_zero]; exact bj0)
    obtain ⟨s, ⟨hs, hb⟩, s0⟩ := (((t.eventually mat).and bs).and self_mem_nhdsWithin).exists
    have s0 : s ≠ 0 := s0
    simp only [hP1] at hs
    have ge : gA o (P1 e) (Gs s e) = gA o (P1 e) (G1 e) + s • D := by
      show gA o (P1 e) (Function.update G1 e (G1 e + s • D) e) = _
      rw [Function.update_self, gA_add, gA_ker hD]
    have hts : ht j (gA o (P1 e) (Gs s e)) = hA ht q g1 j := by
      rw [ge]; refine (Ab.hi j _ _ hb).2 ?_
      rw [← hpin, dotProduct_add, dotProduct_smul, pin0, hD', smul_zero, add_zero]
    set xs := lA ht q core (cA o (wf P1) P1 (Gs s)) with hxs
    have same : ∀ v ∈ A1, xs v = x1 v := fun v hv => by
      rcases v with k | f | e'
      · refine hj0 k (sub1 hv) _ _ ?_
        show ht j0 (cA o (wf P1) P1 (Gs s) (q j0)) = ht j0 (cA o (wf P1) P1 G1 (q j0))
        rcases hq : q j0 with f | e'
        · rfl
        · show ht j0 (gA o (P1 e') (Gs s e')) = ht j0 (gA o (P1 e') (G1 e'))
          by_cases ee : e' = e
          · subst ee
            have jj := jj hq
            subst jj
            rw [hts, htj]
          · have : Gs s e' = G1 e' := Function.update_of_ne ee ..
            rw [this]
      · rfl
      · exact absurd rfl (no1 _ hv e')
    have i1 : xs '' A1 = x1 '' A1 := Set.image_congr same
    have le : Submodule.span ℝ (x1 '' A1) ≤ Submodule.span ℝ (xs '' A) := by rw [← i1]; exact Submodule.span_mono (Set.image_mono sub1)
    have eq := Submodule.eq_of_le_of_finrank_le le (by rw [rk_eq hs A]; omega)
    have mem : xs (gn' e) ∈ Submodule.span ℝ (x1 '' A1) := by rw [eq]; exact Submodule.subset_span ⟨_, he, rfl⟩
    have kl : Submodule.span ℝ (x1 '' A1) ≤ LinearMap.ker (vd n) := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact (memA a).1 (sub1 ha))
    have z1 : n ⬝ᵥ xs (gn' e) = 0 := kl mem
    have z2 : n ⬝ᵥ gA o (P1 e) (Gs s e) = 0 := z1
    rw [ge, dotProduct_add, dotProduct_smul, he0, zero_add, smul_eq_mul, mul_eq_zero] at z2
    exact z2.resolve_left s0
  obtain ⟨al, be, hn⟩ := span2 n (P1 e) pin move
  have val : ∀ v, n ⬝ᵥ v = al * (P1 e ⬝ᵥ v) + be * (pin ⬝ᵥ v) := fun v => by rw [hn, add_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
  obtain ⟨kc, hkc⟩ := Tn j
  have vc0 : pin ⬝ᵥ x1 (.inl kc) = 0 := by rw [hpin]; exact (tab.k j kc).2.2 hkc
  have vc1 : 0 < P1 e ⬝ᵥ x1 (.inl kc) := cpos e kc
  have tabv : ∀ v, 0 ≤ pin ⬝ᵥ x1 v := fun v => by
    rw [hpin]; rcases v with k | c
    · exact (tab.k j k).1
    · exact (tab.c j c).1
  have al0 : 0 ≤ al := by
    have := nn (.inl kc); rw [val, vc0, mul_zero, add_zero] at this
    exact nonneg_of_mul_nonneg_left this vc1
  have be0 : 0 ≤ be := by
    obtain ⟨f, hf⟩ := ex e
    have a : P1 e ⬝ᵥ x1 (.inr (.inl f)) = 0 := hf
    have b : 0 < pin ⬝ᵥ x1 (.inr (.inl f)) := lt_of_le_of_ne (tabv _) fun h => by
      rw [hpin] at h
      have : Sum.inl f = q j := (tab.c j (.inl f)).2.1 h.symm
      rw [hj] at this; simp at this
    have := nn (.inr (.inl f)); rw [val, a, mul_zero, zero_add] at this
    exact nonneg_of_mul_nonneg_left this b
  have Pnn : ∀ v, 0 ≤ P1 e ⬝ᵥ x1 v := fun v => by
    rcases v with k | f | e'
    · exact (cpos e k).le
    · exact wn e f
    · by_cases ee : e' = e
      · subst ee; exact (gA_zero (pos e').ne' (G1 e')).ge
      · exact (gn e e' ee).le
  have evg : ∀ᶠ P in 𝓝 P1, PT b pn ht core q T (cA o (wf P) P G1) ∧ P e ⬝ᵥ o ≠ 0 := by
    have cc : ContinuousAt (fun P => cA o (wf P) P G1) P1 := continuousAt_pi.2 fun c => by
      rcases c with f | e'
      · exact (continuousAt_pi.1 hw) f
      · exact gA_at (cP e') continuousAt_const (pos e').ne'
    refine (cc.eventually good).and ?_
    exact (dot_at (cP e) continuousAt_const).eventually (isOpen_ne.mem_nhds (pos e).ne')
  rcases al0.eq_or_lt with a0 | a0
  · -- the pin
    have b0 : be ≠ 0 := by rintro rfl; exact n0 (by rw [hn, ← a0]; simp)
    filter_upwards [evg] with P hP
    refine ⟨pn j (hA ht q (cA o (wf P) P G1) j), fun h => by have := Ab.po j (hA ht q (cA o (wf P) P G1) j); rw [h, zero_dotProduct] at this; exact zero_ne_one this, fun v hv => ?_⟩
    have z0 : pin ⬝ᵥ x1 v = 0 := by
      have := (memA v).1 hv
      rw [val, ← a0, zero_mul, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left b0
    rw [hpin] at z0
    rcases v with k | c
    · exact (hP.1.k j k).2.2 ((tab.k j k).2.1 z0)
    · exact (hP.1.c j c).2.2 ((tab.c j c).2.1 z0)
  rcases be0.eq_or_lt with b0 | b0
  · -- the plane
    filter_upwards [evg, per] with P hP hper
    refine ⟨P e, fun h => hP.2 (by rw [h, zero_dotProduct]), fun v hv => ?_⟩
    have z0 : P1 e ⬝ᵥ x1 v = 0 := by
      have := (memA v).1 hv
      rw [val, ← b0, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left a0.ne'
    rcases v with k | f | e'
    · exact absurd z0 (cpos e k).ne'
    · exact hper e f z0
    · by_cases ee : e' = e
      · subst ee; exact gA_zero hP.2 (G1 e')
      · exact absurd z0 (gn e e' ee).ne'
  · exfalso
    obtain ⟨d, hd⟩ := nx pin fun v hv => by
      rw [val] at hv
      have h1 := mul_nonneg a0.le (Pnn v)
      have h2 := mul_nonneg b0.le (tabv v)
      have := (add_eq_zero_iff_of_nonneg h1 h2).1 hv
      exact (mul_eq_zero.1 this.2).resolve_left b0.ne'
    have e1 : pin ⬝ᵥ x1 (.inl kc) = d * (n ⬝ᵥ x1 (.inl kc)) := by rw [hd, smul_dotProduct]; rfl
    rw [vc0, val, vc0, mul_zero, add_zero, eq_comm, mul_eq_zero] at e1
    have d0 : d = 0 := e1.resolve_right (mul_pos a0 vc1).ne'
    have p1 : pin ⬝ᵥ o = 1 := by rw [hpin]; exact Ab.po j _
    rw [hd, d0, zero_smul, zero_dotProduct] at p1
    exact zero_ne_one p1

end PT4.Dm.W

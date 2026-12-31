/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.LargeHost
public import Library.NamelessSpaces.EveryHomeo
public import Library.NamelessSpaces.HostFacts
public import Library.NamelessSpaces.GroupBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: exact aut

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Ex

open PT4.Dm (EV Pol fct)

open PT4.Dim (FF Ix)

open PT4.Fp (Reg)

open PT4.Mf (chM hm)

open PT4.Fdm.W.Big

open PT4Fin (hom Eh IsFacet)

open PU6 (IsPolytope IsCombIso)

open PL.N2.Gl

open PL.N2.St (FServedX servedX_iff)

open scoped Classical

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

theorem host_of (T : DatX ρ X V0) (v : G × T.Q) {U : Type} [Fintype U] {x : Basic E0 H0 → U → EV (m + 2)} (Hh : PT4.Fdm.W.Big.Hosts E0 H0 (fun y => T.B y v) (fun y i => T.A y (T.r v i)) x) :
    ∃ H : Hosts (Basic E0 H0) (hv T.D 40 (T.φ v)) (fun (p : IN T.D (T.φ v)) y => fm ρ T.D p.1 y) 0, ∃ e : H.U ≃ U, ∀ y a, chM (m + 1) (H.R y a) = x y (e a) := by
  obtain ⟨reg, K, fK, f, Z, P, tab, h2q, h2v, h3⟩ := Hh
  let J : T.I v → IN T.D (T.φ v) := fun i => ⟨T.ν (T.r v i), (T.hI v _).2 ⟨i, rfl⟩⟩
  have Jb : Function.Bijective J := ⟨fun i j h => T.ri v (T.νi (congrArg Subtype.val h)), fun p => by obtain ⟨i, hi⟩ := (T.hI v p.1).1 p.2; exact ⟨i, Subtype.ext hi⟩⟩
  let j := Equiv.ofBijective J Jb
  let _ : Fintype (IN T.D (T.φ v)) := Fintype.ofEquiv _ j
  let e : Option (IN T.D (T.φ v)) ⊕ K ≃ Option (T.I v) ⊕ K := Equiv.sumCongr (Equiv.optionCongr j.symm) (Equiv.refl K)
  have fj : ∀ (p : IN T.D (T.φ v)) y z, fm ρ T.D p.1 y z = T.A y (T.r v (j.symm p)) ⬝ᵥ chM (m + 1) z := fun p y z => by
    obtain ⟨i, rfl⟩ := j.surjective p
    rw [Equiv.symm_apply_apply]; exact T.hA _ _ _
  have hg : ∀ y (φ : Option (IN T.D (T.φ v)) ⊕ K) z, (Sum.elim (fun o : Option (IN T.D (T.φ v)) => o.elim (-hv T.D 40 (T.φ v) y) fun p => fm ρ T.D p.1 y) (fun k => fo (f y k)) φ : Dual ℝ (Eh (m + 1))) z =
      PT4.Dm.fct (T.B y v) (fun i => T.A y (T.r v i)) (f y) (e φ) ⬝ᵥ chM (m + 1) z := fun y φ z => by
    rcases φ with (_ | p) | k
    · show -(hv T.D 40 (T.φ v) y z) = (-(T.B y v)) ⬝ᵥ _
      rw [neg_dotProduct, T.hB]
    · exact fj p y z
    · rfl
  have xv : ∀ y a, chM (m + 1) ((chM (m + 1)).symm (x y a)) = x y a := fun y a => LinearEquiv.apply_symm_apply _ _
  exact ⟨{
    U := U, K := K, R := fun y a => (chM (m + 1)).symm (x y a), q := fun y k => fo (f y k), inc := fun φ a => Z (e φ) a
    many := Nat.zero_le _
    cone := fun y => cone_of (PT4.Dma.pol_rn (P y) (Equiv.refl U) e) (hg y)
    table := fun y φ a => by rw [hg, xv]; exact tab y (e φ) a
    reg := ⟨fun _ _ => 1, fun _ _ => one_pos, fun a => ⟨by simp only [one_smul]; exact reg a 0, fun k => by simp only [one_smul]; exact reg a k.succ⟩⟩
    H2q := fun y k z h1 h2 => h2q y (chM (m + 1) z) (by show T.B y v ⬝ᵥ _ = 0; rw [← T.hB]; exact h1) (fun i => by have := h2 (j i); rw [fj, Equiv.symm_apply_apply] at this; exact this) k
    H2v := fun y a a' h1 h2 => by
      refine h2v a a' ((tab y (.inl none) a).1 ?_) fun i hi => (tab y (.inl (some i)) a').1 ?_
      · show (-(T.B y v)) ⬝ᵥ _ = 0
        rw [T.hB, xv] at h1; rw [neg_dotProduct, h1, neg_zero]
      · have h := h2 (j i)
        rw [fj, fj, Equiv.symm_apply_apply, xv, xv] at h
        exact h ((tab y (.inl (some i)) a).2 hi)
    H3 := fun w t ht => by
      obtain ⟨y, Ψ, c, hc, -⟩ := h3 (fun a => chM (m + 1) (w a)) (fun k => ve (t k)) fun k a => by rw [ve_dot]; exact ht k a
      refine ⟨y, ((chM (m + 1)).trans Ψ).trans (chM (m + 1)).symm, fun a => ⟨(c a)⁻¹, inv_pos.2 (hc a).1, ?_⟩⟩
      show (chM (m + 1)).symm (Ψ (chM (m + 1) ((chM (m + 1)).symm (x y a)))) = _
      rw [xv, LinearEquiv.symm_apply_eq, map_smul, (hc a).2, smul_smul, inv_mul_cancel₀ (hc a).1.ne', one_smul] }, Equiv.refl U, xv⟩

/-- a system of hosts from hosts at the vertices `(1, q)` -/
def sysOf (T : DatX ρ X V0) (F : ∀ q : T.Q, Hosts (Basic E0 H0) (hv T.D 40 (T.φ (1, q))) (fun (p : IN T.D (T.φ (1, q))) y => fm ρ T.D p.1 y) 0) : HostSys ρ T.D 40 0 := by
  have e : ∀ g (q : T.Q), g • T.φ (1, q) = T.φ (g, q) := fun g q => by rw [← T.φg]; congr 1; exact Prod.ext (mul_one g) rfl
  exact { O := T.Q, base := fun q => T.φ (1, q), base_mem := fun q => (T.φr _).2 ⟨_, rfl⟩, orb := fun u hu => by obtain ⟨⟨g, q⟩, rfl⟩ := (T.φr u).1 hu; exact ⟨g, q, e g q⟩,
          orb_uniq := fun g q q' h => by rw [e] at h; exact congrArg Prod.snd (T.φi h), host := F }

/-- the number of the facets of `P_y` that are not facets of the hosts at the orbit of `v₀` has a bound that depends only on the other hosts -/
theorem oth_bd (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (T : DatX ρ X V0) (F0 F : ∀ q : T.Q, Hosts (Basic E0 H0) (hv T.D 40 (T.φ (1, q))) (fun (p : IN T.D (T.φ (1, q))) y => fm ρ T.D p.1 y) 0) (q0 : T.Q)
    (h : ∀ q, q ≠ q0 → F q = F0 q) (y0 : Basic E0 H0) :
    {Y : Set (Nm (sysOf T F)) | (∃ g o k, o ≠ q0 ∧ Y = FQ (sysOf T F) g o k) ∨ (∃ u ∈ V0, ∃ p ∈ IN T.D u, Y = FM (sysOf T F) p y0) ∨ ∃ Z, Fc X Z ∧ Z ∩ V0 = ∅ ∧ Y = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}}.ncard
      ≤ Nat.card ((G × Σ q : {q : T.Q // q ≠ q0}, (F0 q.1).K) ⊕ T.P ⊕ Set V) := by
  have e : (fun q : {q : T.Q // q ≠ q0} => (F q.1).K) = fun q => (F0 q.1).K := funext fun q => by rw [h q.1 q.2]
  have e2 : Nat.card ((G × Σ q : {q : T.Q // q ≠ q0}, (F0 q.1).K) ⊕ T.P ⊕ Set V) = Nat.card ((G × Σ q : {q : T.Q // q ≠ q0}, (F q.1).K) ⊕ T.P ⊕ Set V) :=
    congrArg (fun t : {q : T.Q // q ≠ q0} → Type => Nat.card ((G × Σ q, t q) ⊕ T.P ⊕ Set V)) e.symm
  rw [e2]
  let ψ : (G × Σ q : {q : T.Q // q ≠ q0}, (F q.1).K) ⊕ T.P ⊕ Set V → Set (Nm (sysOf T F)) := fun x => match x with
    | .inl x => FQ (sysOf T F) x.1 x.2.1.1 x.2.2
    | .inr (.inl p) => FM (sysOf T F) (T.ν p) y0
    | .inr (.inr Z) => {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}
  rw [← Set.ncard_univ]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := ψ) (Set.toFinite _))
  rintro Y (⟨g, o, k, ho, rfl⟩ | ⟨u, hu, p, hp, rfl⟩ | ⟨Z, -, -, rfl⟩)
  · exact ⟨.inl (g, ⟨⟨o, ho⟩, k⟩), trivial, rfl⟩
  · obtain ⟨v, rfl⟩ := (T.φr u).1 hu
    obtain ⟨i, rfl⟩ := (T.hI v p).1 hp
    exact ⟨.inr (.inl _), trivial, rfl⟩
  · exact ⟨.inr (.inr Z), trivial, rfl⟩

end

section

variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}

/--
SOURCE.
HAND PROOF. Fix `v₀` (the vertex `(1, q₀)`) and a point `y₀`. At `v₀` the star is good in the strong sense, so there is one shape and for each `N_* = N₁ = M₁` a host from it. So the record `Large` holds for each `N_*` (`large_of`), with a bound for the number of the other facets that depends only on the choices before `N_*`.
FIDELITY. Order of the quantifiers: the cuts `T`, the data `Sr` of the large hosts and the bound `c` come first, then `N`, then the hosts, then the glued polytopes. The last clause says that the number of the vertices of `P` is more than `N`, so the polytopes for different `N` are not all the same. -/
theorem large_all (C : Carrier ρ X V0) (hne : (Basic E0 H0).Nonempty) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (T : DatX ρ X V0) (y0 : Basic E0 H0) :
    ∃ (Sr : Src r) (c : ℕ), ∀ N (hN : Sr.L + 10 ≤ N), ∃ H : HostSys ρ T.D 40 0, N < Nat.card (Nm H) ∧ ∀ P : Glued H, ∃ L : Large (Sr.host N hN) G (Nm H) (P.P y0) c, ∀ g, L.act g = sg C H g := by
  obtain ⟨v, w, ed, -⟩ := C.G4
  obtain ⟨⟨-, q0⟩, -⟩ := (T.φr v).1 ed.1
  -- the hosts at the other orbits
  have F0' : ∀ q : T.Q, Nonempty (Hosts (Basic E0 H0) (hv T.D 40 (T.φ (1, q))) (fun (p : IN T.D (T.φ (1, q))) y => fm ρ T.D p.1 y) 0) := fun q => by
    obtain ⟨KU, _, D, Γ, -, -, k⟩ := servedX_iff.1 (T.srv (1, q))
    obtain ⟨fU, -, -, Hh⟩ := k D.L D.L le_rfl le_rfl
    exact ⟨(host_of T (1, q) Hh).choose⟩
  let F0 := fun q => (F0' q).some
  obtain ⟨KU, _, D, Γ, O, -, k⟩ := servedX_iff.1 (T.srv (1, q0))
  refine ⟨srcSh D O y0, Nat.card ((G × Σ q : {q : T.Q // q ≠ q0}, (F0 q.1).K) ⊕ T.P ⊕ Set V), fun N hN => ?_⟩
  have hL : D.L ≤ N := by have : D.L + 10 ≤ N := hN; omega
  obtain ⟨fU, big, own, Hh⟩ := k N N hL hL
  obtain ⟨HN, e1, hx⟩ := host_of T (1, q0) Hh
  let F := Function.update F0 q0 HN
  have F1 : F q0 = HN := Function.update_self _ _ _
  -- the facets of the host at `v₀`
  have key : ∃ e : HN.U ≃ ((srcSh D O y0).host N hN).U, (∀ f, ∃ q ∈ ((srcSh D O y0).host N hN).Ex, ∀ a, HN.inc f a ↔ ((srcSh D O y0).host N hN).fn (e a) q = 0) ∧
      (∀ q ∈ ((srcSh D O y0).host N hN).Ex, ∃ f, ∀ a, HN.inc f a ↔ ((srcSh D O y0).host N hN).fn (e a) q = 0) ∧
      ∀ i a, HN.inc (.inl i) a → ¬ (((srcSh D O y0).host N hN).sideU (e a) ∨ ((srcSh D O y0).host N hN).cubeU (e a)) := by
    have fin : Finite (IN T.D (T.φ (1, q0))) := Finite.of_surjective (fun i : T.I (1, q0) => (⟨T.ν (T.r (1, q0) i), (T.hI (1, q0) _).2 ⟨i, rfl⟩⟩ : IN T.D (T.φ (1, q0)))) fun p => by
      obtain ⟨i, hi⟩ := (T.hI (1, q0) p.1).1 p.2; exact ⟨i, Subtype.ext hi⟩
    let _ : Fintype (IN T.D (T.φ (1, q0))) := Fintype.ofFinite _
    have PP := pol_of (HN.cone y0) (chM (r + 3 + 1)) (Equiv.refl _) (h := fun φ => ve ((Sum.elim (fun o : Option (IN T.D (T.φ (1, q0))) => o.elim (-hv T.D 40 (T.φ (1, q0)) y0) fun p => fm ρ T.D p.1 y0) (HN.q y0) φ : Dual ℝ (Eh (r + 3 + 1))))) fun φ z => ve_dot _ z
    obtain ⟨e, he, p1, p2⟩ := facets_Q D O y0 hN (Γ y0) e1 (x := fun a => chM (r + 3 + 1) (HN.R y0 a)) (hx y0) PP
    have tb : ∀ f a, ve ((Sum.elim (fun o : Option (IN T.D (T.φ (1, q0))) => o.elim (-hv T.D 40 (T.φ (1, q0)) y0) fun p => fm ρ T.D p.1 y0) (HN.q y0) f : Dual ℝ (Eh (r + 3 + 1)))) ⬝ᵥ chM (r + 3 + 1) (HN.R y0 a) = 0 ↔ HN.inc f a := fun f a => by
      rw [ve_dot]; exact HN.table y0 f a
    refine ⟨e, fun f => ?_, fun q hq => ?_, fun i a hi => ?_⟩
    · obtain ⟨q, hq, h⟩ := p1 f; exact ⟨q, hq, fun a => (tb f a).symm.trans (h a)⟩
    · obtain ⟨f, h⟩ := p2 q hq; exact ⟨f, fun a => (tb f a).symm.trans (h a)⟩
    · have h0 := (HN.table y0 (.inl i) a).2 hi
      obtain ⟨k, hk⟩ := own y0 (e1 a) (by
        rcases i with _ | p
        · left
          have h0 : -(hv T.D 40 (T.φ (1, q0)) y0 (HN.R y0 a)) = 0 := h0
          rw [T.hB, hx] at h0; exact neg_eq_zero.1 h0
        · right
          obtain ⟨i, hi⟩ := (T.hI (1, q0) p.1).1 p.2
          have h0 : fm ρ T.D p.1 y0 (HN.R y0 a) = 0 := h0
          rw [← hi, T.hA, hx] at h0; exact ⟨i, h0⟩)
      rw [← he] at hk
      generalize e a = t at hk ⊢
      rcases t with u | u | ⟨u, _ | _⟩ | (u | u) | u
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · rintro (h | h) <;> exact h
  rw [← F1] at key
  obtain ⟨e, P1, P2, P3⟩ := key
  refine ⟨sysOf T F, ?_, fun P => large_of C hn P y0 q0 _ e P1 P2 P3 _ (oth_bd C hn T F0 F q0 (fun q hq => Function.update_of_ne hq _ _) y0)⟩
  have c1 : N < Nat.card HN.U := by rw [Nat.card_congr e1, Nat.card_eq_fintype_card]; exact big
  rw [← F1] at c1
  refine c1.trans_le (Nat.card_le_card_of_injective (fun a : (F q0).U => (.inr ((1 : G), ⟨q0, a⟩) : Nm (sysOf T F))) fun a a' h => ?_)
  exact eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (Sum.inr.inj h))).2

end

end PL.N2.Ex

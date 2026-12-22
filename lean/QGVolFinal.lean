import QGVolMain
import QGVolUniq
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Dimension of the gauge invariant vectors and the spectrum of `Q` on them -/

namespace QGVol
open Complex Matrix Finset

/-- the space of gauge invariant vectors -/
def InvSp {N : ℕ} (d : Fin N → ℕ) : Submodule ℂ (Idx d → ℂ) where
  carrier := {v | Inv d v}
  add_mem' := fun {x y} hx hy a => by rw [mulVec_add, hx a, hy a, add_zero]
  zero_mem' := fun a => mulVec_zero _
  smul_mem' := fun c x hx a => by rw [mulVec_smul, hx a, smul_zero]

section
variable {n : ℕ} (hn : 1 ≤ n)

include hn in
theorem spins_sys : Sys n (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2) (Jop (spins n) 3) (Jop (spins n) 4) :=
  sys rfl (Nat.sub_add_cancel hn) rfl rfl rfl
include hn in
theorem spins_w : St (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2) (Jop (spins n) 3) (Jop (spins n) 4) (-(3 / 4)) (w0 (spins n) n) :=
  w0_st rfl (Nat.sub_add_cancel hn) rfl rfl rfl
include hn in
theorem spins_w0 : w0 (spins n) n ≠ 0 := w0_ne rfl (Nat.sub_add_cancel hn) rfl rfl rfl
include hn in
theorem spins_uniq (v : Idx (spins n) → ℂ)
    (hv : St (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2) (Jop (spins n) 3) (Jop (spins n) 4) (-(3 / 4)) v) :
    ∃ c : ℂ, v = c • w0 (spins n) n := w0_uniq rfl (Nat.sub_add_cancel hn) rfl rfl rfl v hv

theorem inv_iff (v : Idx (spins n) → ℂ) : Inv (spins n) v ↔
    ∀ a, (Jop (spins n) 0 a + Jop (spins n) 1 a + Jop (spins n) 2 a + Jop (spins n) 3 a + Jop (spins n) 4 a) *ᵥ v = 0 := by
  unfold Inv; simp only [Fin.sum_univ_five]

include hn in
/-- the space of gauge invariant vectors has dimension `2n` -/
theorem inv_finrank : Module.finrank ℂ (InvSp (spins n)) = 2 * n := by
  have e : InvSp (spins n) = Submodule.span ℂ (Set.range (Sum.elim
      (fun j : Fin n => ov n (triple (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2))
        (triple (Jop (spins n) 0) (fun i => Jop (spins n) 1 i + Jop (spins n) 2 i) (Jop (spins n) 3)) (w0 (spins n) n) j)
      (fun i : Fin n => ev n (triple (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2))
        (triple (Jop (spins n) 0) (fun i => Jop (spins n) 1 i + Jop (spins n) 2 i) (Jop (spins n) 3)) (w0 (spins n) n) i))) := by
    refine le_antisymm (fun v hv => path_span (spins_sys hn) (spins_w hn) (spins_w0 hn) (spins_uniq hn) ((inv_iff v).1 hv)) ?_
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k | k, rfl⟩
    · exact (inv_iff _).2 (o_st (spins_sys hn) (spins_w hn) (spins_w0 hn) k k.2).1.inv
    · exact (inv_iff _).2 (e_all (spins_sys hn) (spins_w hn) (spins_w0 hn) k.2).1.inv
  rw [e, finrank_span_eq_card (path_indep (spins_sys hn) (spins_w hn) (spins_w0 hn))]
  simp [two_mul]

include hn in
/-- for signs `σ = s (4,2,2,0)`, `s ≠ 0`: the real eigenvalues of `Q` on gauge invariant vectors are `s` times those of the matrix `M n` -/
theorem spectrum_iff {t : Fin 5 → Fin 3 → ℝ} {s : ℝ} (hs : s ≠ 0) (h1 : sig (eps t) 0 1 2 = 4 * s)
    (h2 : sig (eps t) 0 1 3 = 2 * s) (h3 : sig (eps t) 0 2 3 = 2 * s) (h4 : sig (eps t) 1 2 3 = 0) (l : ℝ) :
    (∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop t (spins n) *ᵥ v = ((s * l : ℝ) : ℂ) • v)
      ↔ ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = l • u := by
  constructor
  · rintro ⟨v, hv0, hv, hQ⟩
    have hv' := (inv_iff v).1 hv
    refine transfer_back (spins_sys hn) (spins_w hn) (spins_w0 hn) (spins_uniq hn) hv0 hv' ?_
    unfold sig at h1 h2 h3 h4
    rw [Qop, sum_ten (fun I K L => ((eps t I K L : ℝ) : ℂ) • triple (Jop (spins n) I) (Jop (spins n) K) (Jop (spins n) L)),
      reduce (spins_sys hn) hv' (s := (s : ℂ)) (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4),
      ofReal_mul, ← smul_smul] at hQ
    exact smul_right_injective _ (show (s : ℂ) ≠ 0 by exact_mod_cast hs) hQ
  · rintro ⟨u, hu, hM⟩
    exact eig_of_sig h1 h2 h3 h4 hn hu hM
end

/-- the positive eigenvalues of `Q` on gauge invariant vectors, for the vertex `tang` -/
def posEig (n : ℕ) : Set ℝ :=
  {l | 0 < l ∧ ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop tang (spins n) *ᵥ v = (l : ℂ) • v}

theorem tang_iff {n : ℕ} (hn : 1 ≤ n) (l : ℝ) :
    (∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop tang (spins n) *ᵥ v = (l : ℂ) • v)
      ↔ ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = l • u := by
  obtain ⟨h1, h2, h3, h4⟩ := tang_sig
  have := spectrum_iff hn (t := tang) (s := 1) one_ne_zero (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring) h4 l
  rwa [one_mul] at this

/-- every eigenvalue of `Q` on gauge invariant vectors has modulus at least `(3/4) n 2⁻ⁿ`; in particular none is zero -/
theorem all_lower {n : ℕ} (hn : 1 ≤ n) {l : ℝ} {v : Idx (spins n) → ℂ} (hv0 : v ≠ 0) (hv : Inv (spins n) v)
    (hQ : Qop tang (spins n) *ᵥ v = (l : ℂ) • v) : 3 / 4 * n / 2 ^ n ≤ |l| := by
  obtain ⟨u, hu, hM⟩ := (tang_iff hn l).1 ⟨v, hv0, hv, hQ⟩
  exact M_lower n hn l u hu hM

/-- **Theorem 1**: dimension `2n`, a smallest positive eigenvalue `λ₁`, and `(3/4) n 2⁻ⁿ ≤ λ₁ ≤ n √(2n+1) 2⁻ⁿ` -/
theorem main_full (n : ℕ) (hn : 1 ≤ n) : Module.finrank ℂ (InvSp (spins n)) = 2 * n ∧
    ∃ l₁ : ℝ, IsLeast (posEig n) l₁ ∧ 3 / 4 * n / 2 ^ n ≤ l₁ ∧ l₁ ≤ n * √(2 * n + 1) / 2 ^ n := by
  refine ⟨inv_finrank hn, ?_⟩
  have hfin : (posEig n).Finite := by
    refine (Module.End.finite_hasEigenvalue (f := Matrix.toLin' (M n))).subset ?_
    rintro l ⟨_, h⟩
    obtain ⟨u, hu, hM⟩ := (tang_iff hn l).1 h
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := u)
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact hM), hu⟩
  obtain ⟨l, hl, hl2, hv⟩ := main n hn
  obtain ⟨l₁, h1, h2⟩ := Set.exists_min_image (posEig n) id hfin ⟨l, hl, hv⟩
  refine ⟨l₁, ⟨h1, fun x hx => h2 x hx⟩, ?_, (h2 l ⟨hl, hv⟩).trans hl2⟩
  obtain ⟨hp, v, hv0, hvi, hQ⟩ := h1
  have := all_lower hn hv0 hvi hQ
  rwa [abs_of_pos hp] at this

end QGVol
#print axioms QGVol.main_full
#print axioms QGVol.spectrum_iff

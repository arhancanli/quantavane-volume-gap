import QGVolStart
import QGVolChain
import QGVolGeom

/-! # Small non-zero eigenvalues of `Q` at a five-valent vertex -/

namespace QGVol
open Complex Matrix Finset

/-- `Q = Σ_{I<K<L} ε(IKL) J_I · (J_K × J_L)` for `N` edges with tangents `t` and spins `d I / 2` -/
noncomputable def Qop {N : ℕ} (t : Fin N → Fin 3 → ℝ) (d : Fin N → ℕ) : Matrix (Idx d) (Idx d) ℂ :=
  ∑ I, ∑ K, ∑ L, if I < K ∧ K < L then ((eps t I K L : ℝ) : ℂ) • triple (Jop d I) (Jop d K) (Jop d L) else 0

/-- gauge invariant vectors: total spin zero -/
def Inv {N : ℕ} (d : Fin N → ℕ) (v : Idx d → ℂ) : Prop := ∀ a, (∑ I, Jop d I a) *ᵥ v = 0

/-- twice the spins `1/2, (n-1)/2, n/2, n/2, n/2` -/
def spins (n : ℕ) : Fin 5 → ℕ := ![1, n - 1, n, n, n]

theorem sum_ten {V : Type*} [AddCommMonoid V] (f : Fin 5 → Fin 5 → Fin 5 → V) :
    (∑ I, ∑ K, ∑ L, if I < K ∧ K < L then f I K L else 0)
      = f 0 1 2 + f 0 1 3 + f 0 1 4 + f 0 2 3 + f 0 2 4 + f 0 3 4 + f 1 2 3 + f 1 2 4 + f 1 3 4 + f 2 3 4 := by
  simp (decide := true) only [Fin.sum_univ_five, if_true, if_false, add_zero, zero_add]
  simp only [add_assoc]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {S P Q R D : Fin 3 → Matrix ι ι ℂ}

/-- elimination of the last edge on vectors of total spin zero -/
theorem reduce (h : Sys n S P Q R D) {v : ι → ℂ} (hv : ∀ a, (S a + P a + Q a + R a + D a) *ᵥ v = 0)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 s : ℂ} (h1 : a1 - a3 + a5 - a8 = 4 * s) (h2 : a2 - a3 + a6 - a9 = 2 * s)
    (h3 : a4 - a5 + a6 - a10 = 2 * s) (h4 : a7 - a8 + a9 - a10 = 0) :
    (a1 • triple S P Q + a2 • triple S P R + a3 • triple S P D + a4 • triple S Q R + a5 • triple S Q D + a6 • triple S R D
      + a7 • triple P Q R + a8 • triple P Q D + a9 • triple P R D + a10 • triple Q R D) *ᵥ v
      = s • (((4 : ℂ) • triple S P Q + (2 : ℂ) • triple S (fun i => P i + Q i) R) *ᵥ v) := by
  have e3 : triple S P D *ᵥ v = -((triple S P Q + triple S P R) *ᵥ v) := elim h.hS.su2 h.hP h.PS hv
  have e5 : triple S Q D *ᵥ v = -((triple S Q P + triple S Q R) *ᵥ v) := elim h.hS.su2 h.hQ h.QS (fun a => by
    rw [show S a + Q a + P a + R a + D a = S a + P a + Q a + R a + D a by abel]; exact hv a)
  have e6 : triple S R D *ᵥ v = -((triple S R P + triple S R Q) *ᵥ v) := elim h.hS.su2 h.hR h.RS (fun a => by
    rw [show S a + R a + P a + Q a + D a = S a + P a + Q a + R a + D a by abel]; exact hv a)
  have e8 : triple P Q D *ᵥ v = -((triple P Q S + triple P Q R) *ᵥ v) := elim h.hP h.hQ h.QP (fun a => by
    rw [show P a + Q a + S a + R a + D a = S a + P a + Q a + R a + D a by abel]; exact hv a)
  have e9 : triple P R D *ᵥ v = -((triple P R S + triple P R Q) *ᵥ v) := elim h.hP h.hR h.RP (fun a => by
    rw [show P a + R a + S a + Q a + D a = S a + P a + Q a + R a + D a by abel]; exact hv a)
  have e10 : triple Q R D *ᵥ v = -((triple Q R S + triple Q R P) *ᵥ v) := elim h.hQ h.hR h.RQ (fun a => by
    rw [show Q a + R a + S a + P a + D a = S a + P a + Q a + R a + D a by abel]; exact hv a)
  rw [triple_swap (A := S) (B := P) (C := Q) h.QP] at e5
  rw [triple_swap (A := S) (B := P) (C := R) h.RP, triple_swap (A := S) (B := Q) (C := R) h.RQ] at e6
  rw [triple_cyc (A := S) (B := P) (C := Q) h.PS h.QS] at e8
  rw [triple_cyc (A := S) (B := P) (C := R) h.PS h.RS, triple_swap (A := P) (B := Q) (C := R) h.RQ] at e9
  rw [triple_cyc (A := S) (B := Q) (C := R) h.QS h.RS, triple_cyc (A := P) (B := Q) (C := R) h.QP h.RP] at e10
  rw [triple_add₂]
  simp only [add_mulVec, smul_mulVec, neg_mulVec, smul_add] at e3 e5 e6 e8 e9 e10 ⊢
  rw [e3, e5, e6, e8, e9, e10]
  linear_combination (norm := module) h1 • (triple S P Q *ᵥ v) + h2 • (triple S P R *ᵥ v) + h3 • (triple S Q R *ᵥ v) + h4 • (triple P Q R *ᵥ v)
end

/-- for signs `σ = s (4,2,2,0)` every eigenvalue `l` of the matrix `M n` gives the eigenvalue `s l` of `Q` on gauge invariant vectors -/
theorem eig_of_sig {t : Fin 5 → Fin 3 → ℝ} {s : ℝ} (h1 : sig (eps t) 0 1 2 = 4 * s) (h2 : sig (eps t) 0 1 3 = 2 * s)
    (h3 : sig (eps t) 0 2 3 = 2 * s) (h4 : sig (eps t) 1 2 3 = 0) {n : ℕ} (hn : 1 ≤ n) {l : ℝ} {u : Fin n ⊕ Fin n → ℝ}
    (hu : u ≠ 0) (hM : M n *ᵥ u = l • u) :
    ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop t (spins n) *ᵥ v = ((s * l : ℝ) : ℂ) • v := by
  have d1 : spins n 1 + 1 = n := Nat.sub_add_cancel hn
  have hsys := sys (d := spins n) (n := n) rfl d1 rfl rfl rfl
  obtain ⟨v, hv0, hv, hQ⟩ := transfer hsys (w0_st rfl d1 rfl rfl rfl) (w0_ne rfl d1 rfl rfl rfl) hu hM
  refine ⟨v, hv0, fun a => by rw [Fin.sum_univ_five]; exact hv a, ?_⟩
  unfold sig at h1 h2 h3 h4
  rw [Qop, sum_ten (fun I K L => ((eps t I K L : ℝ) : ℂ) • triple (Jop (spins n) I) (Jop (spins n) K) (Jop (spins n) L)),
    reduce hsys hv (s := (s : ℂ)) (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4), hQ,
    smul_smul, ofReal_mul]

/-- **Main theorem.** At the vertex with the tangents `tang` and spins `1/2, (n-1)/2, n/2, n/2, n/2` the operator `Q` has on
gauge invariant vectors an eigenvalue `l` with `0 < l ≤ n √(2n+1) 2⁻ⁿ`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) : ∃ l : ℝ, 0 < l ∧ l ≤ n * √(2 * n + 1) / 2 ^ n ∧
    ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop tang (spins n) *ᵥ v = (l : ℂ) • v := by
  obtain ⟨l, hl, hl2, u, hu, hM⟩ := M_small n hn
  obtain ⟨h1, h2, h3, h4⟩ := tang_sig
  obtain ⟨v, hv, hi, hQ⟩ := eig_of_sig (t := tang) (s := 1) (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring) h4 hn hu hM
  exact ⟨l, hl, hl2, v, hv, hi, by rw [hQ, one_mul]⟩

end QGVol
#print axioms QGVol.main

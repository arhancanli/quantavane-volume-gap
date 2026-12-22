import QGVolTri

/-! # The two steps `X = S·(P×Q)` and `Y = S·((P+Q)×R)` on vectors of total spin zero -/

namespace QGVol
open Complex Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- five commuting angular momenta with spins `1/2, (n-1)/2, n/2, n/2, n/2`, as Hermitian matrices -/
structure Sys (n : ℕ) (S P Q R D : Fin 3 → Matrix ι ι ℂ) : Prop where
  hS : Half S
  hP : Su2 P
  hQ : Su2 Q
  hR : Su2 R
  hD : Su2 D
  PS : ∀ i j, P i * S j = S j * P i
  QS : ∀ i j, Q i * S j = S j * Q i
  RS : ∀ i j, R i * S j = S j * R i
  DS : ∀ i j, D i * S j = S j * D i
  QP : ∀ i j, Q i * P j = P j * Q i
  RP : ∀ i j, R i * P j = P j * R i
  DP : ∀ i j, D i * P j = P j * D i
  RQ : ∀ i j, R i * Q j = Q j * R i
  DQ : ∀ i j, D i * Q j = Q j * D i
  DR : ∀ i j, D i * R j = R j * D i
  cP : dot P P = (((n : ℂ) / 2) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  cQ : dot Q Q = ((((n : ℂ) + 1) / 2) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  cR : dot R R = ((((n : ℂ) + 1) / 2) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  cD : dot D D = ((((n : ℂ) + 1) / 2) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  sS : ∀ a, (S a)ᴴ = S a
  sP : ∀ a, (P a)ᴴ = P a
  sQ : ∀ a, (Q a)ᴴ = Q a
  sR : ∀ a, (R a)ᴴ = R a

/-- total spin zero, and eigenvalue `μ` of `S·(P+Q)` -/
structure St (S P Q R D : Fin 3 → Matrix ι ι ℂ) (μ : ℂ) (v : ι → ℂ) : Prop where
  inv : ∀ a, (S a + P a + Q a + R a + D a) *ᵥ v = 0
  ev : (dot S P + dot S Q) *ᵥ v = μ • v

variable {n : ℕ} {S P Q R D : Fin 3 → Matrix ι ι ℂ}

theorem St.smul {μ : ℂ} {v : ι → ℂ} (h : St S P Q R D μ v) (c : ℂ) : St S P Q R D μ (c • v) :=
  ⟨fun a => by rw [mulVec_smul, h.inv, smul_zero], by rw [mulVec_smul, h.ev, smul_comm]⟩

namespace Sys
variable (h : Sys n S P Q R D)
include h

theorem LS (i j : Fin 3) : (P i + Q i) * S j = S j * (P i + Q i) := by rw [add_mul, mul_add, h.PS, h.QS]
theorem RL (i j : Fin 3) : R i * (P j + Q j) = (P j + Q j) * R i := by rw [add_mul, mul_add, h.RP, h.RQ]
theorem hL : Su2 (fun i => P i + Q i) := h.hP.add h.hQ h.QP

theorem tot_SP (a : Fin 3) : Commute (S a + P a + Q a + R a + D a) (dot S P) :=
  (((rot_dot h.hS.su2 h.hP h.PS a).add_left (commute_dot (h.QS a) (h.QP a))).add_left
    (commute_dot (h.RS a) (h.RP a))).add_left (commute_dot (h.DS a) (h.DP a))

theorem tot_SQ (a : Fin 3) : Commute (S a + P a + Q a + R a + D a) (dot S Q) := by
  have := (((rot_dot h.hS.su2 h.hQ h.QS a).add_left (commute_dot (h.PS a) (fun j => (h.QP j a).symm))).add_left
    (commute_dot (h.RS a) (h.RQ a))).add_left (commute_dot (h.DS a) (h.DQ a))
  rwa [show S a + P a + Q a + R a + D a = S a + Q a + P a + R a + D a by abel]

theorem tot_SR (a : Fin 3) : Commute (S a + P a + Q a + R a + D a) (dot S R) := by
  have := (((rot_dot h.hS.su2 h.hR h.RS a).add_left (commute_dot (h.PS a) (fun j => (h.RP j a).symm))).add_left
    (commute_dot (h.QS a) (fun j => (h.RQ j a).symm))).add_left (commute_dot (h.DS a) (h.DR a))
  rwa [show S a + P a + Q a + R a + D a = S a + R a + P a + Q a + D a by abel]

theorem X_tot (a : Fin 3) : Commute (S a + P a + Q a + R a + D a) (triple S P Q) :=
  commute_triple h.hS h.PS h.QS h.QP (h.tot_SP a) (h.tot_SQ a)

theorem Y_tot (a : Fin 3) : Commute (S a + P a + Q a + R a + D a) (triple S (fun i => P i + Q i) R) :=
  commute_triple h.hS h.LS h.RS h.RL (by rw [dot_add]; exact (h.tot_SP a).add_right (h.tot_SQ a)) (h.tot_SR a)

theorem X_st {μ : ℂ} {v : ι → ℂ} (hv : St S P Q R D μ v) : St S P Q R D (-μ - 1) (triple S P Q *ᵥ v) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [mulVec_mulVec, (h.X_tot a).eq, ← mulVec_mulVec, hv.inv, mulVec_zero]
  · rw [mulVec_mulVec, anti1 h.hS h.hP h.hQ h.PS h.QS h.QP, sub_mulVec, neg_mulVec, ← mulVec_mulVec, hv.ev, mulVec_smul]
    module

theorem Y_st {μ : ℂ} {v : ι → ℂ} (hv : St S P Q R D μ v) :
    St S P Q R D (-μ - 1 / 2) (triple S (fun i => P i + Q i) R *ᵥ v) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [mulVec_mulVec, (h.Y_tot a).eq, ← mulVec_mulVec, hv.inv, mulVec_zero]
  · rw [← dot_add, mulVec_mulVec, anti2 h.hS h.hL h.LS h.RS h.RL, sub_mulVec, neg_mulVec, ← mulVec_mulVec, dot_add, hv.ev,
      mulVec_smul, smul_mulVec]
    module

omit h [DecidableEq ι] in
theorem unquarter {A : Matrix ι ι ℂ} {v : ι → ℂ} {m : ℂ}
    (h : (1 / 4 : ℂ) • A *ᵥ v + (1 / 16 : ℂ) • v = (m * m) • v) : A *ᵥ v = ((2 * m) ^ 2 - 1 / 4) • v := by
  have : A *ᵥ v = (4 : ℂ) • ((1 / 4 : ℂ) • A *ᵥ v + (1 / 16 : ℂ) • v) - (1 / 4 : ℂ) • v := by module
  rw [this, h]; module

/-- `(P+Q)²` is a function of `S·(P+Q)` -/
theorem L_sq {μ : ℂ} {v : ι → ℂ} (hv : St S P Q R D μ v) :
    dot (fun i => P i + Q i) (fun i => P i + Q i) *ᵥ v = ((2 * (μ + 1 / 4)) ^ 2 - 1 / 4) • v := by
  apply unquarter
  have e : qt S (fun i => P i + Q i) *ᵥ v = (μ + 1 / 4) • v := by
    rw [qt, dot_add, add_mulVec, hv.ev, smul_mulVec, one_mulVec]; module
  have := congrArg (· *ᵥ v) (qt_sq h.hS h.hL h.LS)
  simp only [← mulVec_mulVec, e, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec, smul_smul] at this
  exact this.symm

/-- `(S+P+Q)²` is a function of `S·(P+Q)` -/
theorem K_sq {μ : ℂ} {v : ι → ℂ} (hv : St S P Q R D μ v) :
    dot (fun i => S i + (P i + Q i)) (fun i => S i + (P i + Q i)) *ᵥ v = ((2 * (μ + 1 / 2)) ^ 2 - 1 / 4) • v := by
  apply unquarter
  have e : (qt S P + qt S Q) *ᵥ v = (μ + 1 / 2) • v := by
    have : qt S P + qt S Q = dot S P + dot S Q + (1 / 2 : ℂ) • (1 : Matrix ι ι ℂ) := by unfold qt; module
    rw [this, add_mulVec, hv.ev, smul_mulVec, one_mulVec]; module
  have := congrArg (· *ᵥ v) (qt_add_sq h.hS h.hP h.hQ h.PS h.QS h.QP)
  simp only [← mulVec_mulVec, e, mulVec_smul, smul_smul] at this
  rw [this, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]

/-- on vectors of total spin zero `(S+P+Q+R)² = D²` -/
theorem T_sq {v : ι → ℂ} (hv : ∀ a, (S a + P a + Q a + R a + D a) *ᵥ v = 0) :
    dot (fun i => S i + (P i + Q i + R i)) (fun i => S i + (P i + Q i + R i)) *ᵥ v
      = ((((n : ℂ) + 1) / 2) ^ 2 - 1 / 4) • v := by
  have e : ∀ a, (S a + (P a + Q a + R a)) *ᵥ v = -(D a *ᵥ v) := fun a => by
    have := hv a
    rw [add_mulVec] at this
    rw [show S a + (P a + Q a + R a) = S a + P a + Q a + R a by abel]
    exact eq_neg_of_add_eq_zero_left this
  have c : ∀ a, (S a + (P a + Q a + R a)) * D a = D a * (S a + (P a + Q a + R a)) := fun a => by
    simp only [mul_add, add_mul, h.DS, h.DP, h.DQ, h.DR]
  have f : ∀ a, ((S a + (P a + Q a + R a)) * (S a + (P a + Q a + R a))) *ᵥ v = (D a * D a) *ᵥ v := fun a => by
    rw [← mulVec_mulVec, e, mulVec_neg, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_neg, neg_neg, mulVec_mulVec]
  have g : dot D D *ᵥ v = ((((n : ℂ) + 1) / 2) ^ 2 - 1 / 4) • v := by rw [h.cD, smul_mulVec, one_mulVec]
  rw [← g]
  simp only [dot, add_mulVec, f]

theorem X_sq {μ : ℂ} {v : ι → ℂ} (hv : St S P Q R D μ v) : triple S P Q *ᵥ (triple S P Q *ᵥ v)
    = (((2 * (n : ℂ) + 1) ^ 2 / 4 - (2 * μ + 1) ^ 2) * ((2 * μ + 1) ^ 2 - 1 / 4) / 16) • v := by
  rw [triangle h.hS h.hP h.hQ h.PS h.QS h.QP (by rw [h.cP, smul_mulVec, one_mulVec])
    (by rw [h.cQ, smul_mulVec, one_mulVec]) (h.K_sq hv)]
  congr 1; ring

theorem Y_sq {μ : ℂ} {v : ι → ℂ} (hv : St S P Q R D μ v) :
    triple S (fun i => P i + Q i) R *ᵥ (triple S (fun i => P i + Q i) R *ᵥ v)
      = ((2 * μ + 1 / 2) ^ 2 * (((n : ℂ) + 1) ^ 2 - (2 * μ + 1 / 2) ^ 2) / 16) • v := by
  rw [triangle h.hS h.hL h.hR h.LS h.RS h.RL (h.L_sq hv) (by rw [h.cR, smul_mulVec, one_mulVec]) (h.T_sq hv.inv)]
  congr 1; ring

theorem X_herm : (triple S P Q)ᴴ = triple S P Q := triple_herm h.sS h.sP h.sQ h.PS h.QS h.QP

end Sys
end QGVol
#print axioms QGVol.Sys.Y_sq

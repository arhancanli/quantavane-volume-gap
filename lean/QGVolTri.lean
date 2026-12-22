import QGVolAlg
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Order

/-! # The triangle lemma, for matrices acting on vectors -/

namespace QGVol
open Complex

section ring
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem commute_dot {x : R} {S Q : Fin 3 → R} (h1 : ∀ j, Commute x (S j)) (h2 : ∀ j, Commute x (Q j)) :
    Commute x (dot S Q) :=
  (((h1 0).mul_right (h2 0)).add_right ((h1 1).mul_right (h2 1))).add_right ((h1 2).mul_right (h2 2))

/-- `S·M + 1/4`, whose square is `(M² + 1/4)/4` -/
noncomputable def qt (S M : Fin 3 → R) : R := dot S M + (1 / 4 : ℂ) • (1 : R)

theorem qt_sq {S M : Fin 3 → R} (hS : Half S) (hM : Su2 M) (hc : ∀ i j, M i * S j = S j * M i) :
    qt S M * qt S M = (1 / 4 : ℂ) • dot M M + (1 / 16 : ℂ) • (1 : R) := by
  simp only [qt, add_mul, mul_add, sq_dot hS hM hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem dot_add (S P Q : Fin 3 → R) : dot S (fun i => P i + Q i) = dot S P + dot S Q := by
  simp only [dot, mul_add]; abel

/-- `(S·P + S·Q + 1/2)² = ((S+P+Q)² + 1/4)/4` -/
theorem qt_add_sq {S P Q : Fin 3 → R} (hS : Half S) (hP : Su2 P) (hQ : Su2 Q)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i) :
    (qt S P + qt S Q) * (qt S P + qt S Q)
      = (1 / 4 : ℂ) • dot (fun i => S i + (P i + Q i)) (fun i => S i + (P i + Q i)) + (1 / 16 : ℂ) • (1 : R) := by
  have hc : ∀ i j, (P i + Q i) * S j = S j * (P i + Q i) := fun i j => by rw [add_mul, mul_add, hPS, hQS]
  have h1 := sq_dot hS (hP.add hQ hQP) hc
  have h2 := dot_add_half hS hc
  have h3 : qt S P + qt S Q = dot S (fun i => P i + Q i) + (1 / 2 : ℂ) • (1 : R) := by
    rw [dot_add]; unfold qt; module
  rw [h2, h3]
  simp only [add_mul, mul_add, h1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem triple_eq {S P Q : Fin 3 → R} (hS : Half S)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i) :
    triple S P Q = (-I) • (qt S P * qt S Q - qt S Q * qt S P) := by
  have h : qt S P * qt S Q - qt S Q * qt S P = dot S P * dot S Q - dot S Q * dot S P := by
    simp only [qt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  rw [h, comm_dot hS.su2 hPS hQS hQP, smul_smul]; simp

theorem qt_c1 {S P Q : Fin 3 → R} (hS : Half S) (hP : Su2 P)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQP : ∀ i j, Q i * P j = P j * Q i) :
    qt S P * qt S P * qt S Q = qt S Q * (qt S P * qt S P) := by
  have h : Commute (dot P P) (dot S Q) :=
    commute_dot (fun j => (commute_dot (fun i => (hPS i j).symm) (fun i => (hPS i j).symm)).symm)
      (fun j => (commute_dot (fun i => hQP j i) (fun i => hQP j i)).symm)
  rw [qt_sq hS hP hPS]
  simp only [qt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.eq]
  module

theorem qt_c2 {S P Q : Fin 3 → R} (hS : Half S) (hQ : Su2 Q)
    (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i) :
    qt S Q * qt S Q * qt S P = qt S P * (qt S Q * qt S Q) :=
  qt_c1 hS hQ hQS (fun i j => (hQP j i).symm)

/-- `(S·P + S·Q) X = -X (S·P + S·Q) - X` for `X = S·(P×Q)` -/
theorem anti1 {S P Q : Fin 3 → R} (hS : Half S) (hP : Su2 P) (hQ : Su2 Q)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i) :
    (dot S P + dot S Q) * triple S P Q = -(triple S P Q * (dot S P + dot S Q)) - triple S P Q := by
  have h := tri_anti (qt_c1 hS hP hPS hQP) (qt_c2 hS hQ hQS hQP)
  have h3 : dot S P + dot S Q = (qt S P + qt S Q) - (1 / 2 : ℂ) • (1 : R) := by unfold qt; module
  rw [triple_eq hS hPS hQS hQP, h3]
  generalize qt S P * qt S Q - qt S Q * qt S P = c at h ⊢
  generalize qt S P + qt S Q = s at h ⊢
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- `(S·P) X = -X (S·P) - X/2` for `X = S·(P×Q)` -/
theorem anti2 {S P Q : Fin 3 → R} (hS : Half S) (hP : Su2 P)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i) :
    dot S P * triple S P Q = -(triple S P Q * dot S P) - (1 / 2 : ℂ) • triple S P Q := by
  have h := tri_anti' (qt_c1 hS hP hPS hQP)
  have h3 : dot S P = qt S P - (1 / 4 : ℂ) • (1 : R) := by unfold qt; module
  rw [triple_eq hS hPS hQS hQP, h3]
  generalize qt S P * qt S Q - qt S Q * qt S P = c at h ⊢
  generalize qt S P = s at h ⊢
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- what commutes with `S·P` and `S·Q` commutes with `S·(P×Q)` -/
theorem commute_triple {x : R} {S P Q : Fin 3 → R} (hS : Half S)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i)
    (h1 : Commute x (dot S P)) (h2 : Commute x (dot S Q)) : Commute x (triple S P Q) := by
  have e1 : Commute x (qt S P) := h1.add_right ((Commute.one_right x).smul_right _)
  have e2 : Commute x (qt S Q) := h2.add_right ((Commute.one_right x).smul_right _)
  rw [triple_eq hS hPS hQS hQP]
  exact ((e1.mul_right e2).sub_right (e2.mul_right e1)).smul_right _

theorem triple_add (P Q R₁ R₂ : Fin 3 → R) :
    triple P Q (fun a => R₁ a + R₂ a) = triple P Q R₁ + triple P Q R₂ := by
  simp only [triple]; noncomm_ring

theorem triple_add₂ (P R₁ R₂ Q : Fin 3 → R) :
    triple P (fun a => R₁ a + R₂ a) Q = triple P R₁ Q + triple P R₂ Q := by
  simp only [triple]; noncomm_ring
end ring

section mat
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Triangle lemma.** If `P² = p² - 1/4`, `Q² = q² - 1/4` and `(S+P+Q)² = r² - 1/4` on `v`, with `S` of spin one half, then
`(S·(P×Q))² v = Δ² v` with `16 Δ² = ((p+q)² - r²)(r² - (p-q)²)` -/
theorem triangle {S P Q : Fin 3 → Matrix ι ι ℂ} (hS : Half S) (hP : Su2 P) (hQ : Su2 Q)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i)
    {p q r : ℂ} {v : ι → ℂ} (h1 : dot P P *ᵥ v = (p ^ 2 - 1 / 4) • v) (h2 : dot Q Q *ᵥ v = (q ^ 2 - 1 / 4) • v)
    (h3 : dot (fun i => S i + (P i + Q i)) (fun i => S i + (P i + Q i)) *ᵥ v = (r ^ 2 - 1 / 4) • v) :
    triple S P Q *ᵥ (triple S P Q *ᵥ v) = (((p + q) ^ 2 - r ^ 2) * (r ^ 2 - (p - q) ^ 2) / 16) • v := by
  set a := qt S P with ha
  set b := qt S Q with hb
  have c1 : a * a * b = b * (a * a) := qt_c1 hS hP hPS hQP
  have c2 : b * b * a = a * (b * b) := qt_c2 hS hQ hQS hQP
  have e1 : (a * a) *ᵥ v = (p ^ 2 / 4) • v := by
    rw [ha, qt_sq hS hP hPS, add_mulVec, smul_mulVec, smul_mulVec, h1, one_mulVec]; module
  have e2 : (b * b) *ᵥ v = (q ^ 2 / 4) • v := by
    rw [hb, qt_sq hS hQ hQS, add_mulVec, smul_mulVec, smul_mulVec, h2, one_mulVec]; module
  have e3 : ((a + b) * (a + b)) *ᵥ v = (r ^ 2 / 4) • v := by
    rw [ha, hb, qt_add_sq hS hP hQ hPS hQS hQP, add_mulVec, smul_mulVec, smul_mulVec, h3, one_mulVec]; module
  have e4 : (a * b + b * a) *ᵥ v = (r ^ 2 / 4 - p ^ 2 / 4 - q ^ 2 / 4) • v := by
    have : a * b + b * a = (a + b) * (a + b) - a * a - b * b := by noncomm_ring
    rw [this, sub_mulVec, sub_mulVec, e1, e2, e3]; module
  have e5 : ((a * b - b * a) * (a * b - b * a)) *ᵥ v
      = ((r ^ 2 / 4 - p ^ 2 / 4 - q ^ 2 / 4) ^ 2 - 4 * (p ^ 2 / 4 * (q ^ 2 / 4))) • v := by
    rw [tri_sq c1 c2, sub_mulVec, ← mulVec_mulVec, e4, mulVec_smul, e4, smul_mulVec, ← mulVec_mulVec, e2, mulVec_smul, e1]
    module
  rw [triple_eq hS hPS hQS hQP, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, e5, smul_smul, smul_smul]
  congr 1
  linear_combination ((r ^ 2 / 4 - p ^ 2 / 4 - q ^ 2 / 4) ^ 2 - 4 * (p ^ 2 / 4 * (q ^ 2 / 4))) * I_sq

theorem herm_sq_zero {X : Matrix ι ι ℂ} (h : Xᴴ = X) {v : ι → ℂ} (h2 : X *ᵥ (X *ᵥ v) = 0) : X *ᵥ v = 0 := by
  rw [← dotProduct_star_self_eq_zero, star_mulVec, ← dotProduct_mulVec, h, h2, dotProduct_zero]

theorem triple_herm {S P Q : Fin 3 → Matrix ι ι ℂ} (h1 : ∀ a, (S a)ᴴ = S a) (h2 : ∀ a, (P a)ᴴ = P a)
    (h3 : ∀ a, (Q a)ᴴ = Q a) (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i)
    (hQP : ∀ i j, Q i * P j = P j * Q i) : (triple S P Q)ᴴ = triple S P Q := by
  have hPS' : ∀ i j x, P i * (S j * x) = S j * (P i * x) := fun i j x => swap' (hPS i j) x
  simp only [triple, conjTranspose_add, conjTranspose_mul, conjTranspose_sub, h1, h2, h3, sub_mul, mul_sub, mul_assoc,
    hPS, hQP, hQS, hPS'] <;> abel

theorem triple_kill (P Q Z : Fin 3 → Matrix ι ι ℂ) {v : ι → ℂ} (h : ∀ a, Z a *ᵥ v = 0) : triple P Q Z *ᵥ v = 0 := by
  simp only [triple, mul_sub, add_mulVec, sub_mulVec, ← mulVec_mulVec, h, mulVec_zero, sub_self, add_zero]

/-- on vectors of total spin zero the last edge can be removed -/
theorem elim {P Q R₁ R₂ D : Fin 3 → Matrix ι ι ℂ} (hP : Su2 P) (hQ : Su2 Q) (hQP : ∀ i j, Q i * P j = P j * Q i)
    {v : ι → ℂ} (h : ∀ a, (P a + Q a + R₁ a + R₂ a + D a) *ᵥ v = 0) :
    triple P Q D *ᵥ v = -((triple P Q R₁ + triple P Q R₂) *ᵥ v) := by
  have h1 := triple_kill P Q (fun a => P a + Q a + R₁ a + R₂ a + D a) h
  rw [triple_add P Q (fun a => P a + Q a + R₁ a + R₂ a) D, triple_add P Q (fun a => P a + Q a + R₁ a) R₂,
    triple_add P Q (fun a => P a + Q a) R₁, triple_add P Q P Q, triple_self hP hQ hQP, zero_add, add_mulVec] at h1
  exact eq_neg_of_add_eq_zero_right h1
end mat

end QGVol
#print axioms QGVol.triangle

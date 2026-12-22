import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Identities for commuting angular momenta in a complex algebra -/

namespace QGVol
open Complex

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- the relations `[A_x, A_y] = i A_z` and cyclic -/
structure Su2 (A : Fin 3 → R) : Prop where
  h01 : A 0 * A 1 - A 1 * A 0 = I • A 2
  h12 : A 1 * A 2 - A 2 * A 1 = I • A 0
  h20 : A 2 * A 0 - A 0 * A 2 = I • A 1

/-- spin one half: `S_a S_b = δ_ab / 4 + (i/2) ε_abc S_c` -/
structure Half (S : Fin 3 → R) : Prop where
  sq : ∀ i, S i * S i = (1 / 4 : ℂ) • (1 : R)
  h01 : S 0 * S 1 = (I / 2) • S 2
  h12 : S 1 * S 2 = (I / 2) • S 0
  h20 : S 2 * S 0 = (I / 2) • S 1
  h10 : S 1 * S 0 = (-I / 2) • S 2
  h21 : S 2 * S 1 = (-I / 2) • S 0
  h02 : S 0 * S 2 = (-I / 2) • S 1

/-- `A · B` -/
def dot (A B : Fin 3 → R) : R := A 0 * B 0 + A 1 * B 1 + A 2 * B 2

/-- `A · (B × C)` -/
def triple (A B C : Fin 3 → R) : R :=
  A 0 * (B 1 * C 2 - B 2 * C 1) + A 1 * (B 2 * C 0 - B 0 * C 2) + A 2 * (B 0 * C 1 - B 1 * C 0)

macro "msI" : tactic => `(tactic| (match_scalars <;>
  (first | ring1 | (ring_nf; done) | (ring_nf; simp only [I_sq, I_pow_three, I_pow_four]; ring_nf; done)
         | (simp; done) | (ring_nf; simp; done) | (ring_nf; simp; ring_nf; done))))

theorem Half.su2 {S : Fin 3 → R} (h : Half S) : Su2 S := by
  constructor
  · rw [h.h01, h.h10]; module
  · rw [h.h12, h.h21]; module
  · rw [h.h20, h.h02]; module

section pbw
variable {A : Fin 3 → R} (h : Su2 A)
include h
theorem Su2.e10 : A 1 * A 0 = A 0 * A 1 - I • A 2 := by rw [← h.h01]; abel
theorem Su2.e21 : A 2 * A 1 = A 1 * A 2 - I • A 0 := by rw [← h.h12]; abel
theorem Su2.e20 : A 2 * A 0 = A 0 * A 2 + I • A 1 := by rw [← h.h20]; abel
theorem Su2.f10 (x : R) : A 1 * (A 0 * x) = A 0 * (A 1 * x) - I • (A 2 * x) := by
  rw [← mul_assoc, h.e10, sub_mul, smul_mul_assoc, mul_assoc]
theorem Su2.f21 (x : R) : A 2 * (A 1 * x) = A 1 * (A 2 * x) - I • (A 0 * x) := by
  rw [← mul_assoc, h.e21, sub_mul, smul_mul_assoc, mul_assoc]
theorem Su2.f20 (x : R) : A 2 * (A 0 * x) = A 0 * (A 2 * x) + I • (A 1 * x) := by
  rw [← mul_assoc, h.e20, add_mul, smul_mul_assoc, mul_assoc]

/-- the Casimir operator commutes with each component -/
theorem Su2.casimir (i : Fin 3) : Commute (dot A A) (A i) := by
  have e10 := h.e10; have e21 := h.e21; have e20 := h.e20
  have f10 := h.f10; have f21 := h.f21; have f20 := h.f20
  unfold Commute SemiconjBy dot
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, add_mul, mul_add, mul_sub, sub_mul, mul_assoc,
    e10, e21, e20, f10, f21, f20,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul] <;> msI
end pbw

theorem swap' {x y : R} (h : x * y = y * x) (z : R) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, h, mul_assoc]

theorem Su2.add {A B : Fin 3 → R} (hA : Su2 A) (hB : Su2 B) (hc : ∀ i j, B i * A j = A j * B i) :
    Su2 (fun i => A i + B i) := by
  constructor
  · change (A 0 + B 0) * (A 1 + B 1) - (A 1 + B 1) * (A 0 + B 0) = I • (A 2 + B 2)
    rw [smul_add, ← hA.h01, ← hB.h01]; simp only [mul_add, add_mul, hc]; abel
  · change (A 1 + B 1) * (A 2 + B 2) - (A 2 + B 2) * (A 1 + B 1) = I • (A 0 + B 0)
    rw [smul_add, ← hA.h12, ← hB.h12]; simp only [mul_add, add_mul, hc]; abel
  · change (A 2 + B 2) * (A 0 + B 0) - (A 0 + B 0) * (A 2 + B 2) = I • (A 1 + B 1)
    rw [smul_add, ← hA.h20, ← hB.h20]; simp only [mul_add, add_mul, hc]; abel

/-- `(S·M)² = M²/4 - (S·M)/2` for spin one half -/
theorem sq_dot {S M : Fin 3 → R} (hS : Half S) (hM : Su2 M) (hc : ∀ i j, M i * S j = S j * M i) :
    dot S M * dot S M = (1 / 4 : ℂ) • dot M M - (1 / 2 : ℂ) • dot S M := by
  have key : ∀ i j, (S i * M i) * (S j * M j) = (S i * S j) * (M i * M j) := fun i j =>
    Commute.mul_mul_mul_comm (hc i j) _ _
  have e10 := hM.e10; have e21 := hM.e21; have e20 := hM.e20
  simp only [dot, add_mul, mul_add, key, hS.sq, hS.h01, hS.h12, hS.h20, hS.h10, hS.h21, hS.h02,
    smul_mul_assoc, one_mul, e10, e21, e20, mul_sub, mul_smul_comm, smul_sub, smul_add, smul_smul]
  msI

/-- `(S+M)² = 3/4 + M² + 2 S·M` -/
theorem dot_add_half {S M : Fin 3 → R} (hS : Half S) (hc : ∀ i j, M i * S j = S j * M i) :
    dot (fun i => S i + M i) (fun i => S i + M i) = (3 / 4 : ℂ) • (1 : R) + dot M M + (2 : ℂ) • dot S M := by
  simp only [dot, add_mul, mul_add, hS.sq, hc]
  module

/-- `S + M` commutes with `S·M` -/
theorem rot_dot {S M : Fin 3 → R} (hS : Su2 S) (hM : Su2 M) (hc : ∀ i j, M i * S j = S j * M i) (i : Fin 3) :
    Commute (S i + M i) (dot S M) := by
  have hc' : ∀ i j x, M i * (S j * x) = S j * (M i * x) := fun i j x => swap' (hc i j) x
  have e10 := hM.e10; have e21 := hM.e21; have e20 := hM.e20
  have f10 := hS.f10; have f21 := hS.f21; have f20 := hS.f20
  unfold Commute SemiconjBy dot
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, add_mul, mul_add, mul_sub, sub_mul, mul_assoc,
    hc, hc', e10, e21, e20, f10, f21, f20,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul] <;> msI

/-- `[S·A, S·B] = i S·(A×B)` -/
theorem comm_dot {S A B : Fin 3 → R} (hS : Su2 S) (hA : ∀ i j, A i * S j = S j * A i)
    (hB : ∀ i j, B i * S j = S j * B i) (hAB : ∀ i j, B i * A j = A j * B i) :
    dot S A * dot S B - dot S B * dot S A = I • triple S A B := by
  have hA' : ∀ i j x, A i * (S j * x) = S j * (A i * x) := fun i j x => swap' (hA i j) x
  have hB' : ∀ i j x, B i * (S j * x) = S j * (B i * x) := fun i j x => swap' (hB i j) x
  have f10 := hS.f10; have f21 := hS.f21; have f20 := hS.f20
  simp only [dot, triple, add_mul, mul_add, mul_sub, sub_mul, mul_assoc,
    hA, hB, hAB, hA', hB', f10, f21, f20,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
  msI

/-- the triangle identity: `[a,b]² = (ab+ba)² - 4a²b²` when `a²` commutes with `b` and `b²` with `a` -/
theorem tri_sq {a b : R} (h1 : a * a * b = b * (a * a)) (h2 : b * b * a = a * (b * b)) :
    (a * b - b * a) * (a * b - b * a) = (a * b + b * a) * (a * b + b * a) - (4 : ℂ) • (a * a * (b * b)) := by
  have k1 : a * b * (b * a) = a * a * (b * b) := by
    calc a * b * (b * a) = a * (b * b * a) := by noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  have k2 : b * a * (a * b) = a * a * (b * b) := by
    calc b * a * (a * b) = b * (a * a * b) := by noncomm_ring
      _ = b * b * a * a := by rw [h1]; noncomm_ring
      _ = _ := by rw [h2, mul_assoc, h2]; noncomm_ring
  have : (a * b - b * a) * (a * b - b * a)
      = (a * b + b * a) * (a * b + b * a) - (2 : ℂ) • (a * b * (b * a)) - (2 : ℂ) • (b * a * (a * b)) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add]; module
  rw [this, k1, k2]; module

theorem tri_anti {a b : R} (h1 : a * a * b = b * (a * a)) (h2 : b * b * a = a * (b * b)) :
    (a + b) * (a * b - b * a) = -((a * b - b * a) * (a + b)) := by
  have : (a + b) * (a * b - b * a) + (a * b - b * a) * (a + b)
      = (a * a * b - b * (a * a)) - (b * b * a - a * (b * b)) := by noncomm_ring
  rw [h1, h2, sub_self, sub_self, sub_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem tri_anti' {a b : R} (h1 : a * a * b = b * (a * a)) :
    a * (a * b - b * a) = -((a * b - b * a) * a) := by
  have : a * (a * b - b * a) + (a * b - b * a) * a = a * a * b - b * (a * a) := by noncomm_ring
  rw [h1, sub_self] at this
  exact eq_neg_of_add_eq_zero_left this

/-- `A·(B×A) + A·(B×B) = 0` for commuting angular momenta: this removes the fifth edge -/
theorem triple_self {A B : Fin 3 → R} (hA : Su2 A) (hB : Su2 B) (hc : ∀ i j, B i * A j = A j * B i) :
    triple A B A + triple A B B = 0 := by
  have hc' : ∀ i j x, B i * (A j * x) = A j * (B i * x) := fun i j x => swap' (hc i j) x
  have e10 := hB.e10; have e21 := hB.e21; have e20 := hB.e20
  have f10 := hA.f10; have f21 := hA.f21; have f20 := hA.f20
  simp only [triple, mul_sub, hc, hc', e10, e21, e20, f10, f21, f20, mul_add, mul_smul_comm]
  module

theorem triple_swap {A B C : Fin 3 → R} (hBC : ∀ i j, C i * B j = B j * C i) :
    triple A C B = -triple A B C := by
  simp only [triple, hBC]; noncomm_ring

theorem triple_cyc {A B C : Fin 3 → R} (hAB : ∀ i j, B i * A j = A j * B i) (hAC : ∀ i j, C i * A j = A j * C i) :
    triple B C A = triple A B C := by
  have hAB' : ∀ i j x, B i * (A j * x) = A j * (B i * x) := fun i j x => swap' (hAB i j) x
  simp only [triple, hAC, mul_sub, hAB']; abel

end QGVol

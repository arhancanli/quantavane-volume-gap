import QGVolStep
import QGVolRep

/-! # The first vector `o_1` of the path, explicitly, in the tensor product of the five spins -/

namespace QGVol
open Complex Matrix Finset
open scoped ComplexOrder

/-- a Hermitian angular momentum vanishes on `w` as soon as `J_z` and `J_+` do -/
theorem kill_all {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Fin 3 → Matrix ι ι ℂ} (hA : Su2 A) (hh : ∀ a, (A a)ᴴ = A a)
    {w : ι → ℂ} (hz : A 2 *ᵥ w = 0) (he : (A 0 + I • A 1) *ᵥ w = 0) (a : Fin 3) : A a *ᵥ w = 0 := by
  have h1 : (A 0 + I • A 1) * (A 0 - I • A 1) = (A 0 - I • A 1) * (A 0 + I • A 1) + (2 : ℂ) • A 2 := by
    have := hA.h01
    have h3 : (A 0 + I • A 1) * (A 0 - I • A 1) - (A 0 - I • A 1) * (A 0 + I • A 1) = (-2 * I) • (A 0 * A 1 - A 1 * A 0) := by
      simp only [add_mul, mul_sub, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
    rw [this, smul_smul, show -2 * I * I = 2 by linear_combination (-2) * I_sq] at h3
    rw [← h3]; abel
  have h2 : (A 0 - I • A 1) *ᵥ w = 0 := by
    have e : (A 0 - I • A 1)ᴴ = A 0 + I • A 1 := by
      rw [conjTranspose_sub, conjTranspose_smul, hh, hh, show star I = -I from Complex.conj_I]; module
    rw [← dotProduct_star_self_eq_zero, star_mulVec, ← dotProduct_mulVec, e, mulVec_mulVec, h1, add_mulVec, ← mulVec_mulVec, he,
      smul_mulVec, hz]
    simp
  rw [add_mulVec, smul_mulVec] at he
  rw [sub_mulVec, smul_mulVec] at h2
  have e0 : A 0 *ᵥ w = 0 := by
    have : A 0 *ᵥ w = (1 / 2 : ℂ) • ((A 0 *ᵥ w + I • A 1 *ᵥ w) + (A 0 *ᵥ w - I • A 1 *ᵥ w)) := by module
    rw [this, he, h2]; simp
  have e1 : A 1 *ᵥ w = 0 := by
    rw [e0, zero_add] at he
    exact (smul_eq_zero.1 he).resolve_left I_ne_zero
  fin_cases a
  · exact e0
  · exact e1
  · exact hz

/-- coefficients of the vector of spin zero in `1/2 ⊗ (n-1)/2 ⊗ n/2` -/
noncomputable def cc (n s k m : ℕ) : ℝ :=
  if s + k + m = n then (-1) ^ m * √(if s = 0 then (n : ℝ) - k else k + 1) else 0
/-- coefficients of the vector of spin zero in `n/2 ⊗ n/2` -/
noncomputable def zz (n k l : ℕ) : ℝ := if k + l = n then (-1) ^ k else 0

theorem cc_E (n s k m : ℕ) (hs : s ≤ 1) :
    √(((s : ℝ) + 1) * (1 - s)) * cc n (s + 1) k m + √(((k : ℝ) + 1) * ((n : ℝ) - 1 - k)) * cc n s (k + 1) m
      + √(((m : ℝ) + 1) * (n - m)) * cc n s k (m + 1) = 0 := by
  have pos : ∀ s k m : ℕ, s + k + m = n → cc n s k m = (-1) ^ m * √(if s = 0 then (n : ℝ) - k else k + 1) := fun _ _ _ h => if_pos h
  have neg : ∀ s k m : ℕ, ¬ s + k + m = n → cc n s k m = 0 := fun _ _ _ h => if_neg h
  by_cases h : s + k + m + 1 = n
  · rw [pos (s + 1) k m (by omega), pos s (k + 1) m (by omega), pos s k (m + 1) (by omega), if_neg (show ¬ s + 1 = 0 by omega)]
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · have hn : (n : ℝ) = k + m + 1 := by rw [← h]; push_cast; ring
      have a1 : √((((0 : ℕ) : ℝ) + 1) * (1 - ((0 : ℕ) : ℝ))) = 1 := by simp
      have a2 : √(((k : ℝ) + 1) * ((n : ℝ) - 1 - k)) = √((k : ℝ) + 1) * √(m : ℝ) := by
        rw [← Real.sqrt_mul hk]; congr 1; rw [hn]; ring
      have a3 : √((n : ℝ) - ((k + 1 : ℕ) : ℝ)) = √(m : ℝ) := by congr 1; rw [hn]; push_cast; ring
      have a4 : √(((m : ℝ) + 1) * ((n : ℝ) - m)) = √((m : ℝ) + 1) * √((k : ℝ) + 1) := by
        rw [← Real.sqrt_mul hm]; congr 1; rw [hn]; ring
      have a5 : √((n : ℝ) - k) = √((m : ℝ) + 1) := by congr 1; rw [hn]; ring
      rw [if_pos rfl, if_pos rfl, a1, a2, a3, a4, a5, pow_succ]
      linear_combination (-1) ^ m * √((k : ℝ) + 1) * Real.mul_self_sqrt hm0 - (-1) ^ m * √((k : ℝ) + 1) * Real.mul_self_sqrt hm
    · have hn : (n : ℝ) = k + m + 2 := by rw [← h]; push_cast; ring
      have a1 : √((((1 : ℕ) : ℝ) + 1) * (1 - ((1 : ℕ) : ℝ))) = 0 := by simp
      have a2 : √(((k : ℝ) + 1) * ((n : ℝ) - 1 - k)) = √((k : ℝ) + 1) * √((m : ℝ) + 1) := by
        rw [← Real.sqrt_mul hk]; congr 1; rw [hn]; ring
      have a3 : √(((k + 1 : ℕ) : ℝ) + 1) = √((k : ℝ) + 2) := by congr 1; push_cast; ring
      have a4 : √(((m : ℝ) + 1) * ((n : ℝ) - m)) = √((m : ℝ) + 1) * √((k : ℝ) + 2) := by
        rw [← Real.sqrt_mul hm]; congr 1; rw [hn]; ring
      rw [if_neg one_ne_zero, if_neg one_ne_zero, a1, a2, a3, a4, pow_succ]; ring
  · rw [neg _ _ _ (by omega), neg _ _ _ (by omega), neg _ _ _ (by omega)]; ring

theorem zz_E (n k l : ℕ) : √(((k : ℝ) + 1) * (n - k)) * zz n (k + 1) l + √(((l : ℝ) + 1) * (n - l)) * zz n k (l + 1) = 0 := by
  unfold zz
  by_cases h : k + l + 1 = n
  · rw [if_pos (by omega), if_pos (by omega)]
    subst h; push_cast
    rw [show ((k : ℝ) + 1) * (k + l + 1 - k) = (l + 1) * (k + l + 1 - l) by ring, pow_succ]; ring
  · rw [if_neg (by omega), if_neg (by omega)]; ring

section
variable {N : ℕ} {d : Fin N → ℕ}
theorem act_up (K : Fin N) (w : Idx d → ℂ) (x : Idx d) (g : ℕ → ℂ) (hg : ∀ k : Fin (d K + 1), w (Function.update x K k) = g k) :
    (act d K (up (d K)) *ᵥ w) x = ((√(((x K : ℕ) + 1) * (d K - (x K : ℕ))) : ℝ) : ℂ) * g (x K + 1) := by
  rw [act_mulVec]; simp only [hg]; exact up_sum _ g

theorem act_hz (K : Fin N) (w : Idx d → ℂ) (x : Idx d) :
    (act d K (hz (d K)) *ᵥ w) x = ((d K : ℂ) / 2 - (x K : ℕ)) * w x := by
  rw [act_mulVec, sum_eq_single (x K)]
  · rw [hz, diagonal_apply_eq, Function.update_eq_self]
  · intro k _ hk; rw [hz, diagonal_apply_ne _ hk.symm, zero_mul]
  · simp

theorem Jop_up (K : Fin N) : Jop d K 0 + I • Jop d K 1 = act d K (up (d K)) := by
  have : up (d K) = spinM (d K) 0 + I • spinM (d K) 1 := by
    change up (d K) = (1 / 2 : ℂ) • (up (d K) + (up (d K))ᴴ) + I • ((-I / 2) • (up (d K) - (up (d K))ᴴ))
    rw [smul_smul, show I * (-I / 2) = 1 / 2 by linear_combination (-1 / 2) * I_sq]; module
  have h := congrArg (actHom d K) this
  rw [map_add, map_smul] at h
  exact h.symm
end

section start
variable {d : Fin 5 → ℕ} {n : ℕ} (h0 : d 0 = 1) (h1 : d 1 + 1 = n) (h2 : d 2 = n) (h3 : d 3 = n) (h4 : d 4 = n)

include h0 h1 h2 h3 h4 in
theorem sys : Sys n (Jop d 0) (Jop d 1) (Jop d 2) (Jop d 3) (Jop d 4) where
  hS := Jop_half d h0
  hP := Jop_su2 d 1
  hQ := Jop_su2 d 2
  hR := Jop_su2 d 3
  hD := Jop_su2 d 4
  PS := Jop_comm d (by decide)
  QS := Jop_comm d (by decide)
  RS := Jop_comm d (by decide)
  DS := Jop_comm d (by decide)
  QP := Jop_comm d (by decide)
  RP := Jop_comm d (by decide)
  DP := Jop_comm d (by decide)
  RQ := Jop_comm d (by decide)
  DQ := Jop_comm d (by decide)
  DR := Jop_comm d (by decide)
  cP := by rw [Jop_cas, ← h1]; push_cast; rfl
  cQ := by rw [Jop_cas, h2]
  cR := by rw [Jop_cas, h3]
  cD := by rw [Jop_cas, h4]
  sS := Jop_herm d 0
  sP := Jop_herm d 1
  sQ := Jop_herm d 2
  sR := Jop_herm d 3

/-- the product of the two vectors of spin zero -/
noncomputable def w0 (d : Fin 5 → ℕ) (n : ℕ) : Idx d → ℂ := fun x =>
  ((cc n (x 0) (x 1) (x 2) * zz n (x 3) (x 4) : ℝ) : ℂ)

include h0 h1 h2 in
theorem w0_left (a : Fin 3) : (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) *ᵥ w0 d n = 0 := by
  have c10 : ∀ i j, Jop d 1 i * Jop d 0 j = Jop d 0 j * Jop d 1 i := Jop_comm d (by decide)
  have c20 : ∀ i j, Jop d 2 i * Jop d 0 j = Jop d 0 j * Jop d 2 i := Jop_comm d (by decide)
  have c21 : ∀ i j, Jop d 2 i * Jop d 1 j = Jop d 1 j * Jop d 2 i := Jop_comm d (by decide)
  have hd1 : ((d 1 : ℕ) : ℝ) = n - 1 := by rw [← h1]; push_cast; ring
  have hr0 : ((d 0 : ℕ) : ℝ) = 1 := by rw [h0]; simp
  have hr2 : ((d 2 : ℕ) : ℝ) = n := by rw [h2]
  have hc0 : ((d 0 : ℕ) : ℂ) = 1 := by rw [h0]; simp
  have hc2 : ((d 2 : ℕ) : ℂ) = n := by rw [h2]
  refine kill_all (A := fun a => Jop d 0 a + (Jop d 1 a + Jop d 2 a))
    ((Jop_su2 d 0).add ((Jop_su2 d 1).add (Jop_su2 d 2) c21) (fun i j => by rw [add_mul, mul_add, c10, c20]))
    (fun a => by rw [conjTranspose_add, conjTranspose_add, Jop_herm, Jop_herm, Jop_herm]) ?_ ?_ a
  · funext x
    change ((act d 0 (hz (d 0)) + (act d 1 (hz (d 1)) + act d 2 (hz (d 2)))) *ᵥ w0 d n) x = 0
    rw [add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, act_hz, act_hz, act_hz, ← add_mul, ← add_mul]
    by_cases h : (x 0 : ℕ) + x 1 + x 2 = n
    · have e : ((x 0 : ℕ) : ℂ) + ((x 1 : ℕ) : ℂ) + ((x 2 : ℕ) : ℂ) = n := by exact_mod_cast h
      have e1 : ((d 1 : ℕ) : ℂ) + 1 = n := by exact_mod_cast h1
      have : ((d 0 : ℕ) : ℂ) / 2 - ((x 0 : ℕ) : ℂ) + (((d 1 : ℕ) : ℂ) / 2 - ((x 1 : ℕ) : ℂ) + (((d 2 : ℕ) : ℂ) / 2 - ((x 2 : ℕ) : ℂ))) = 0 := by
        linear_combination (1 / 2) * hc0 + (1 / 2) * e1 + (1 / 2) * hc2 - e
      rw [this, zero_mul]
    · simp [w0, cc, h]
  · funext x
    have : (Jop d 0 0 + (Jop d 1 0 + Jop d 2 0)) + I • (Jop d 0 1 + (Jop d 1 1 + Jop d 2 1))
        = act d 0 (up (d 0)) + act d 1 (up (d 1)) + act d 2 (up (d 2)) := by
      rw [← Jop_up, ← Jop_up, ← Jop_up]; module
    change (((Jop d 0 0 + (Jop d 1 0 + Jop d 2 0)) + I • (Jop d 0 1 + (Jop d 1 1 + Jop d 2 1))) *ᵥ w0 d n) x = 0
    rw [this, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply,
      act_up 0 _ x (fun k => ((cc n k (x 1) (x 2) * zz n (x 3) (x 4) : ℝ) : ℂ)) (fun k => by simp [w0]),
      act_up 1 _ x (fun k => ((cc n (x 0) k (x 2) * zz n (x 3) (x 4) : ℝ) : ℂ)) (fun k => by simp [w0]),
      act_up 2 _ x (fun k => ((cc n (x 0) (x 1) k * zz n (x 3) (x 4) : ℝ) : ℂ)) (fun k => by simp [w0])]
    have e := cc_E n (x 0) (x 1) (x 2) (by have := (x 0).2; omega)
    rw [hd1, hr0, hr2]
    simp only [← ofReal_mul, ← ofReal_add]
    rw [ofReal_eq_zero]
    linear_combination (zz n (x 3) (x 4)) * e

include h3 h4 in
theorem w0_right (a : Fin 3) : (Jop d 3 a + Jop d 4 a) *ᵥ w0 d n = 0 := by
  have hr3 : ((d 3 : ℕ) : ℝ) = n := by rw [h3]
  have hr4 : ((d 4 : ℕ) : ℝ) = n := by rw [h4]
  have hc3 : ((d 3 : ℕ) : ℂ) = n := by rw [h3]
  have hc4 : ((d 4 : ℕ) : ℂ) = n := by rw [h4]
  refine kill_all (A := fun a => Jop d 3 a + Jop d 4 a)
    ((Jop_su2 d 3).add (Jop_su2 d 4) (Jop_comm d (by decide)))
    (fun a => by rw [conjTranspose_add, Jop_herm, Jop_herm]) ?_ ?_ a
  · funext x
    change ((act d 3 (hz (d 3)) + act d 4 (hz (d 4))) *ᵥ w0 d n) x = 0
    rw [add_mulVec, Pi.add_apply, act_hz, act_hz, ← add_mul]
    by_cases h : (x 3 : ℕ) + x 4 = n
    · have e : ((x 3 : ℕ) : ℂ) + ((x 4 : ℕ) : ℂ) = n := by exact_mod_cast h
      have : ((d 3 : ℕ) : ℂ) / 2 - ((x 3 : ℕ) : ℂ) + (((d 4 : ℕ) : ℂ) / 2 - ((x 4 : ℕ) : ℂ)) = 0 := by
        linear_combination (1 / 2) * hc3 + (1 / 2) * hc4 - e
      rw [this, zero_mul]
    · simp [w0, zz, h]
  · funext x
    have : (Jop d 3 0 + Jop d 4 0) + I • (Jop d 3 1 + Jop d 4 1) = act d 3 (up (d 3)) + act d 4 (up (d 4)) := by
      rw [← Jop_up, ← Jop_up]; module
    change (((Jop d 3 0 + Jop d 4 0) + I • (Jop d 3 1 + Jop d 4 1)) *ᵥ w0 d n) x = 0
    rw [this, add_mulVec, Pi.add_apply,
      act_up 3 _ x (fun k => ((cc n (x 0) (x 1) (x 2) * zz n k (x 4) : ℝ) : ℂ)) (fun k => by simp [w0]),
      act_up 4 _ x (fun k => ((cc n (x 0) (x 1) (x 2) * zz n (x 3) k : ℝ) : ℂ)) (fun k => by simp [w0])]
    have e := zz_E n (x 3) (x 4)
    rw [hr3, hr4]
    simp only [← ofReal_mul, ← ofReal_add]
    rw [ofReal_eq_zero]
    linear_combination (cc n (x 0) (x 1) (x 2)) * e

include h0 h1 h2 h3 h4 in
theorem w0_ne : w0 d n ≠ 0 := by
  intro h
  have := congrFun h (fun I => ⟨if I = 2 ∨ I = 4 then d I else 0, by split_ifs <;> omega⟩)
  have hn : (0 : ℝ) < n := by rw [← h1]; positivity
  simp [w0, cc, zz, h2, h4] at this
  exact absurd this (by omega)

include h0 h1 h2 h3 h4 in
theorem w0_st : St (Jop d 0) (Jop d 1) (Jop d 2) (Jop d 3) (Jop d 4) (-(3 / 4)) (w0 d n) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [show Jop d 0 a + Jop d 1 a + Jop d 2 a + Jop d 3 a + Jop d 4 a
      = (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) + (Jop d 3 a + Jop d 4 a) by abel, add_mulVec, w0_left h0 h1 h2, w0_right h3 h4, add_zero]
  · have e : dot (Jop d 0) (Jop d 1) + dot (Jop d 0) (Jop d 2)
        = dot (Jop d 0) (fun a => Jop d 0 a + (Jop d 1 a + Jop d 2 a)) - (3 / 4 : ℂ) • (1 : Matrix (Idx d) (Idx d) ℂ) := by
      rw [dot_add _ (Jop d 0), dot_add]
      have : dot (Jop d 0) (Jop d 0) = (3 / 4 : ℂ) • (1 : Matrix (Idx d) (Idx d) ℂ) := by
        simp only [dot, (Jop_half d h0).sq]; module
      rw [this]; abel
    have z : dot (Jop d 0) (fun a => Jop d 0 a + (Jop d 1 a + Jop d 2 a)) *ᵥ w0 d n = 0 := by
      simp only [dot, add_mulVec _ _ (w0 d n), ← mulVec_mulVec]
      simp only [← add_mulVec, w0_left h0 h1 h2, mulVec_zero, add_zero]
    rw [e, sub_mulVec, z, smul_mulVec, one_mulVec]; module
end start

end QGVol
#print axioms QGVol.w0_st
#print axioms QGVol.w0_ne

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The tridiagonal matrix of the theorem: factorisation, determinant, upper bound -/

namespace QGVol
open Matrix Finset

/-- `2 Δ(s,(n+1)/2,(n+1)/2)` -/
noncomputable def wk (n : ℕ) (s : ℝ) : ℝ := 1 / 2 * s * √((n + 1 - s) * (n + 1 + s))
/-- `4 Δ(n/2,(n+1)/2,s+1/2)` -/
noncomputable def st (n : ℕ) (s : ℝ) : ℝ := √(s * (s + 1) * (n - s) * (n + 1 + s))

/-- the matrix `B`; row and column `i : Fin n` stand for `s = i + 1` -/
noncomputable def B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (j : ℕ) = i then wk n ((i : ℕ) + 1) else if (j : ℕ) = i + 1 then st n ((i : ℕ) + 1) else 0

/-- the symmetric `2n × 2n` matrix `(0, Bᵀ; B, 0)` -/
noncomputable def M (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 0 (B n)ᵀ (B n) 0

def N (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if (j : ℕ) = i + 1 then 1 else 0
noncomputable def dE (n : ℕ) (i : ℕ) : ℝ := √((i + 1) * (n + 1 + (i + 1)))
noncomputable def dO (n : ℕ) (i : ℕ) : ℝ := √((i + 1) * (n + 1 - (i + 1)))

theorem sub_nn {n i : ℕ} (h : i < n) : (1 : ℝ) ≤ n - i := by
  have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at this; linarith

theorem dE_sq (n i : ℕ) : dE n i ^ 2 = (i + 1) * (n + 1 + (i + 1)) := Real.sq_sqrt (by positivity)
theorem dO_sq {n i : ℕ} (h : i < n) : dO n i ^ 2 = (i + 1) * (n + 1 - (i + 1)) :=
  Real.sq_sqrt (mul_nonneg (by positivity) (by linarith [sub_nn h]))
theorem dE_pos (n i : ℕ) : 0 < dE n i := Real.sqrt_pos.2 (by positivity)
theorem dO_pos {n i : ℕ} (h : i < n) : 0 < dO n i :=
  Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith [sub_nn h]))

/-- `B = ½ D_E (1 + 2N) D_O` -/
theorem B_fac (n : ℕ) : B n = (1 / 2 : ℝ) •
    (diagonal (fun i : Fin n => dE n i) * (1 + (2 : ℝ) • N n) * diagonal (fun i : Fin n => dO n i)) := by
  ext i j
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul]
  simp only [B, N, Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h1 : (j : ℕ) = i
  · obtain rfl : j = i := Fin.ext h1
    have hs : (0 : ℝ) ≤ (j : ℕ) + 1 := by positivity
    have : dE n j * dO n j = ((j : ℕ) + 1) * √((n + 1 - ((j : ℕ) + 1)) * (n + 1 + ((j : ℕ) + 1))) := by
      unfold dE dO
      rw [← Real.sqrt_mul (by positivity), show ((j : ℕ) + 1 : ℝ) * (n + 1 + ((j : ℕ) + 1)) * (((j : ℕ) + 1) * (n + 1 - ((j : ℕ) + 1)))
        = ((j : ℕ) + 1 : ℝ) ^ 2 * ((n + 1 - ((j : ℕ) + 1)) * (n + 1 + ((j : ℕ) + 1))) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
    rw [if_pos rfl, wk, if_pos rfl, if_neg (show ¬ (j : ℕ) = j + 1 by omega)]; linear_combination (-1 / 2) * this
  · have h1' : i ≠ j := fun h => h1 (by rw [h])
    by_cases h2 : (j : ℕ) = i + 1
    · have : dE n i * dO n j = st n ((i : ℕ) + 1) := by
        unfold dE dO st
        rw [← Real.sqrt_mul (by positivity), h2]; congr 1; push_cast; ring
      rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2, ← this]; ring
    · rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2]; ring

theorem det_U (n : ℕ) : (1 + (2 : ℝ) • N n).det = 1 := by
  rw [det_of_isUpperTriangular]
  · refine prod_eq_one fun i _ => ?_
    simp [N]
  · intro i j hij
    have hij : (j : ℕ) < i := hij
    have h1 : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have h2 : ¬ (j : ℕ) = i + 1 := by omega
    simp [N, h1, h2]

theorem det_B (n : ℕ) : (B n).det = (1 / 2) ^ n * ((∏ i : Fin n, dE n i) * ∏ i : Fin n, dO n i) := by
  rw [B_fac, det_smul, det_mul, det_mul, det_diagonal, det_diagonal, det_U, mul_one, Fintype.card_fin]

theorem det_B_pos (n : ℕ) : 0 < (B n).det := by
  rw [det_B]
  exact mul_pos (by positivity) (mul_pos (prod_pos fun i _ => dE_pos n i) (prod_pos fun i _ => dO_pos i.2))

theorem prod_a (n : ℕ) : ∏ i ∈ range n, ((i : ℝ) + 1) = n.factorial := by
  exact_mod_cast prod_range_add_one_eq_factorial n

theorem prod_b (n : ℕ) : ∏ i ∈ range n, ((n : ℝ) + 1 - (i + 1)) = n.factorial := by
  rw [← prod_a, ← prod_range_reflect (fun i : ℕ => (i : ℝ) + 1)]
  refine prod_congr rfl fun i hi => ?_
  have h : i + 1 ≤ n := mem_range.1 hi
  have : n - 1 - i = n - (i + 1) := by omega
  rw [this, Nat.cast_sub h]; push_cast; ring

theorem prod_c (n m : ℕ) : ((n + 1).factorial : ℝ) * ∏ i ∈ range m, ((n : ℝ) + 1 + (i + 1)) = (n + 1 + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show n + 1 + (m + 1) = (n + 1 + m) + 1 by ring, Nat.factorial_succ (n + 1 + m)]
    push_cast; ring

/-- `(det B)² = 4⁻ⁿ n!² (2n+1)!/(n+1)` -/
theorem det_B_sq (n : ℕ) :
    (B n).det ^ 2 = (n.factorial : ℝ) ^ 2 * (2 * n + 1).factorial / ((n + 1) * 4 ^ n) := by
  rw [det_B, mul_pow, mul_pow, ← prod_pow, ← prod_pow]
  simp only [dE_sq, fun i : Fin n => dO_sq i.2]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i : ℝ) + 1) * (n + 1 + (i + 1))) n,
    Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i : ℝ) + 1) * (n + 1 - (i + 1))) n,
    prod_mul_distrib, prod_mul_distrib, prod_a, prod_b]
  have h := prod_c n n
  rw [show n + 1 + n = 2 * n + 1 by ring, Nat.factorial_succ] at h
  push_cast at h
  have h1 : ((1 / 2 : ℝ) ^ n) ^ 2 = 1 / 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, ← _root_.one_div_pow]; norm_num
  rw [h1, ← h]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- `|det (0,Bᵀ;B,0)| = (det B)²` -/
theorem det_M (n : ℕ) : |(M n).det| = (B n).det ^ 2 := by
  have h : M n * M n = fromBlocks ((B n)ᵀ * B n) 0 0 (B n * (B n)ᵀ) := by
    simp [M, fromBlocks_multiply]
  have h2 : (M n).det ^ 2 = ((B n).det ^ 2) ^ 2 := by
    rw [sq, ← det_mul, h, det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose]; ring
  rw [← abs_of_nonneg (sq_nonneg (B n).det)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h2

theorem N_mulVec {n : ℕ} (F : ℕ → ℝ) (i : Fin n) :
    (N n *ᵥ fun j : Fin n => F j) i = if (i : ℕ) + 1 < n then F (i + 1) else 0 := by
  simp only [mulVec, dotProduct, N, ite_mul, one_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) + 1 then F j else 0) n, sum_ite_eq' (range n) ((i : ℕ) + 1) F]
  simp

/-- a real matrix with a test vector has a small singular value, which is attained -/
theorem small_sv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0) (v : Fin n → ℝ) (hv : v ≠ 0) (c : ℝ)
    (hc : 0 ≤ c) (h : A *ᵥ v ⬝ᵥ A *ᵥ v ≤ c ^ 2 * (v ⬝ᵥ v)) :
    ∃ l : ℝ, 0 < l ∧ l ≤ c ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ Aᵀ *ᵥ (A *ᵥ x) = l ^ 2 • x := by
  have hH : (Aᵀ * A).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  set T := (Aᵀ * A).toEuclideanLin with hTdef
  have hin : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ (T x) x = A *ᵥ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hTdef, star_trivial]
    change x.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ x.ofLp = _
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hno : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    intro x
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have hv0 : WithLp.toLp 2 v ≠ (0 : EuclideanSpace ℝ (Fin n)) := fun h0 => hv (by
    have := congrArg WithLp.ofLp h0; simpa using this)
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨_, _, hv0⟩⟩
  have hev := hT.hasEigenvalue_iInf_of_finiteDimensional
  set m : ℝ := ⨅ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 }, RCLike.re (inner ℝ (T x) x) / ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 with hm
  have hmle : m ≤ c ^ 2 := by
    have hb : BddBelow (Set.range fun x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 } =>
        RCLike.re (inner ℝ (T x) x) / ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp only [hin, RCLike.re_to_real]
      exact div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (sq_nonneg _)
    refine (ciInf_le hb ⟨_, hv0⟩).trans ?_
    simp only [hin, RCLike.re_to_real, hno]
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      (fun h0 => hv (dotProduct_self_eq_zero.1 h0.symm))
    exact (div_le_iff₀ hpos).2 h
  obtain ⟨x, hx⟩ := hev.exists_hasEigenvector
  have hx1 : (Aᵀ * A) *ᵥ x.ofLp = m • x.ofLp := congrArg WithLp.ofLp hx.apply_eq_smul
  have hx0 : x.ofLp ≠ 0 := fun h0 => hx.2 (by ext i; simp [h0])
  have hmpos : 0 < m := by
    have h1 : A *ᵥ x.ofLp ⬝ᵥ A *ᵥ x.ofLp = m * (x.ofLp ⬝ᵥ x.ofLp) := by
      rw [← hin, hx.apply_eq_smul, inner_smul_left, real_inner_self_eq_norm_sq, hno]; simp
    have h2 : A *ᵥ x.ofLp ≠ 0 := fun h0 => hx0 (eq_zero_of_mulVec_eq_zero hdet h0)
    have h3 : 0 < A *ᵥ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      (fun h0 => h2 (dotProduct_self_eq_zero.1 h0.symm))
    have h4 : 0 ≤ x.ofLp ⬝ᵥ x.ofLp := sum_nonneg fun i _ => mul_self_nonneg _
    rw [h1] at h3
    exact pos_of_mul_pos_left h3 h4
  refine ⟨√m, Real.sqrt_pos.2 hmpos, (Real.sqrt_le_left hc).2 hmle, x.ofLp, hx0, ?_⟩
  rw [mulVec_mulVec, hx1, Real.sq_sqrt hmpos.le]

/-- the test vector `v_s = (-1/2)^(s-1)/√(s(n+1-s))` -/
theorem test_vec (m : ℕ) : ∃ v : Fin (m + 1) → ℝ, v ≠ 0 ∧
    B (m + 1) *ᵥ v ⬝ᵥ B (m + 1) *ᵥ v
      ≤ (((m + 1 : ℕ) : ℝ) * √(2 * ((m + 1 : ℕ) : ℝ) + 1) / 2 ^ (m + 1)) ^ 2 * (v ⬝ᵥ v) := by
  set n := m + 1 with hn
  let w : ℕ → ℝ := fun i => (-1 / 2) ^ i
  let v : Fin n → ℝ := fun i => w i / dO n i
  have hw : diagonal (fun i : Fin n => dO n i) *ᵥ v = fun i : Fin n => w i := by
    ext i
    rw [mulVec_diagonal]
    exact mul_div_cancel₀ _ (dO_pos i.2).ne'
  have hB : ∀ i : Fin n, (B n *ᵥ v) i = if (i : ℕ) + 1 < n then 0 else 1 / 2 * dE n i * w i := by
    intro i
    rw [B_fac, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw, Pi.smul_apply, mulVec_diagonal, add_mulVec,
      one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, N_mulVec]
    split_ifs
    · simp only [w, pow_succ, smul_eq_mul]; ring
    · simp only [smul_eq_mul]; ring
  have h1 : B n *ᵥ v ⬝ᵥ B n *ᵥ v = n * (2 * n + 1) / 4 ^ n := by
    simp only [dotProduct, hB]
    rw [Fin.sum_univ_castSucc, sum_eq_zero]
    · simp only [Fin.val_last, hn, lt_irrefl, if_false, zero_add]
      have := dE_sq n m
      rw [show 1 / 2 * dE (m + 1) m * w m * (1 / 2 * dE (m + 1) m * w m) = 1 / 4 * dE n m ^ 2 * (w m * w m) by
        rw [hn]; ring, this, ← mul_pow, hn]
      norm_num [pow_succ]; rw [one_div, inv_pow]; field_simp; ring
    · intro i _
      have : (i.castSucc : ℕ) + 1 < n := by simp [hn]
      rw [if_pos this]; ring
  have h2 : (1 : ℝ) / n ≤ v ⬝ᵥ v := by
    have h0 : (0 : ℕ) < n := by omega
    have := single_le_sum (f := fun i : Fin n => v i * v i) (fun i _ => mul_self_nonneg _) (mem_univ ⟨0, h0⟩)
    refine le_trans (le_of_eq ?_) this
    have h3 := dO_sq h0
    simp only [v, w, pow_zero]
    rw [div_mul_div_comm, ← sq (dO n 0), h3]; simp
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  refine ⟨v, ?_, ?_⟩
  · intro h0
    rw [h0, dotProduct_zero] at h2
    exact absurd h2 (not_le.2 (by positivity))
  · rw [h1]
    have h4 : ((n : ℝ) * √(2 * n + 1) / 2 ^ n) ^ 2 = n ^ 2 * (2 * n + 1) / 4 ^ n := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4]
    calc (n : ℝ) * (2 * n + 1) / 4 ^ n = n ^ 2 * (2 * n + 1) / 4 ^ n * (1 / n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `M` has an eigenvalue `l` with `0 < l ≤ n √(2n+1) 2⁻ⁿ` -/
theorem M_small (n : ℕ) (hn : 1 ≤ n) : ∃ l : ℝ, 0 < l ∧ l ≤ n * √(2 * n + 1) / 2 ^ n ∧
    ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = l • u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, hv, h⟩ := test_vec m
  obtain ⟨l, hl, hlc, x, hx, hxl⟩ := small_sv _ (det_B_pos _).ne' v hv _ (by positivity) h
  refine ⟨l, hl, hlc, Sum.elim x (l⁻¹ • B (m + 1) *ᵥ x), fun h0 => hx ?_, ?_⟩
  · ext i; exact congrFun h0 (Sum.inl i)
  · rw [M, fromBlocks_mulVec]
    ext i
    rcases i with i | i
    · simp only [zero_mulVec, zero_add, Sum.elim_inl, Sum.elim_comp_inr, mulVec_smul, hxl, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [zero_mulVec, add_zero, Sum.elim_inr, Sum.elim_comp_inl, Pi.smul_apply, smul_eq_mul]
      field_simp

end QGVol
#print axioms QGVol.det_B_sq
#print axioms QGVol.M_small

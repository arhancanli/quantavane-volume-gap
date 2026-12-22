import QGVolSec
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The limit of `λ₁ 2ⁿ / n^{3/2}` -/

namespace QGVol
open Matrix Finset Filter Topology

/-- `‖a‖²` and `‖b‖²` of the rank one part `T = a bᵀ` of `B⁻¹` -/
noncomputable def Sa (n : ℕ) : ℝ := ∑ k ∈ range n, 4 * (1 / 4 : ℝ) ^ k / (((k : ℝ) + 1) * (n + 1 - ((k : ℝ) + 1)))
noncomputable def Sb (n : ℕ) : ℝ := ∑ i ∈ range n, (4 : ℝ) ^ i / (((i : ℝ) + 1) * (n + 1 + ((i : ℝ) + 1)))

noncomputable def nrm {n : ℕ} (v : Fin n → ℝ) : ℝ := √(v ⬝ᵥ v)

theorem dot_nn {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ => mul_self_nonneg _
theorem nrm_eq {n : ℕ} (v : Fin n → ℝ) : nrm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq, nrm]; congr 1
  simp [dotProduct, sq]
theorem nrm_add {n : ℕ} (v w : Fin n → ℝ) : nrm (v + w) ≤ nrm v + nrm w := by
  simp only [nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _
theorem nrm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : nrm (c • v) = |c| * nrm v := by
  simp only [nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
theorem nrm_dot {n : ℕ} (v w : Fin n → ℝ) : |v ⬝ᵥ w| ≤ nrm v * nrm w := by
  rw [← Real.sqrt_sq_eq_abs, nrm, nrm, ← Real.sqrt_mul (dot_nn v)]
  refine Real.sqrt_le_sqrt ?_
  have := sum_mul_sq_le_sq_mul_sq univ v w
  simpa [dotProduct, sq] using this
theorem nrm_pos {n : ℕ} {v : Fin n → ℝ} (h : v ≠ 0) : 0 < nrm v :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (dot_nn v) fun h0 => h (dotProduct_self_eq_zero.1 h0.symm))

noncomputable def fa (n : ℕ) : Fin n → ℝ := fun k => va n k
noncomputable def fb (n : ℕ) : Fin n → ℝ := fun i => vb n i
/-- `D = B⁻¹ - T` -/
noncomputable def Dz {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ := fun k => ∑ i : Fin n, (Ci n k i - va n k * vb n i) * z i

theorem nrm_fa (n : ℕ) : nrm (fa n) = √(Sa n) := by
  unfold nrm Sa fa; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ k / (((k : ℝ) + 1) * (n + 1 - ((k : ℝ) + 1)))) n]
  exact sum_congr rfl fun k _ => by rw [← sq, va_sq]
theorem nrm_fb (n : ℕ) : nrm (fb n) = √(Sb n) := by
  unfold nrm Sb fb; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (4 : ℝ) ^ i / (((i : ℝ) + 1) * (n + 1 + ((i : ℝ) + 1)))) n]
  exact sum_congr rfl fun k _ => by rw [← sq, vb_sq]

theorem Dz_le {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) : nrm (Dz z) ≤ √(4 / (3 * ((n : ℝ) + 2))) * nrm z := by
  unfold nrm
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h := (cs_mat (fun k i : Fin n => Ci n k i - va n k * vb n i) z).trans
    (mul_le_mul_of_nonneg_right (HS_diff n hn) (sum_nonneg fun i _ => sq_nonneg _))
  simpa [dotProduct, sq, Dz] using h

theorem solve_split {n : ℕ} {x z : Fin n → ℝ} (h : B n *ᵥ x = z) : x = (fb n ⬝ᵥ z) • fa n + Dz z := by
  ext k
  rw [solve h k]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, fa, fb, Dz, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem two_sided {n : ℕ} (hn : 1 ≤ n) {l₁ : ℝ} (h1 : IsLeast {l : ℝ | 0 < l ∧ ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = l • u} l₁) :
    |1 / l₁ - √(Sa n) * √(Sb n)| ≤ √(4 / (3 * ((n : ℝ) + 2))) := by
  obtain ⟨⟨h0, u, hu0, hu⟩, hmin⟩ := h1
  set h := √(4 / (3 * ((n : ℝ) + 2))) with hh
  rw [← nrm_fa, ← nrm_fb, abs_le]
  constructor
  · -- `‖a‖‖b‖ ≤ 1/l₁ + h`, from the vector `B⁻¹ b`
    have hU : IsUnit (B n).det := (det_B_pos n).ne'.isUnit
    set w := (B n)⁻¹ *ᵥ fb n with hw
    have hBw : B n *ᵥ w = fb n := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    have hb0 : fb n ≠ 0 := fun h0 => by
      have : vb n 0 = 0 := congrFun h0 ⟨0, hn⟩
      have h2 := vb_sq n 0
      rw [this] at h2
      have : (0 : ℝ) < 4 ^ 0 / (((0 : ℕ) + 1) * (n + 1 + ((0 : ℕ) + 1))) := by positivity
      rw [← h2] at this; simp at this
    have hw0 : w ≠ 0 := fun h0 => hb0 (by rw [← hBw, h0, mulVec_zero])
    have pw := nrm_pos hw0
    have pb := nrm_pos hb0
    obtain ⟨l, hl, hlc, x, hx, hxl⟩ := small_sv _ (det_B_pos n).ne' w hw0 (nrm (fb n) / nrm w) (by positivity) (by
      rw [hBw, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      unfold nrm; rw [Real.sq_sqrt (dot_nn _), Real.sq_sqrt (dot_nn _)])
    have hl1 : l₁ ≤ l := hmin ⟨hl, Sum.elim x (l⁻¹ • B n *ᵥ x), fun h0 => hx (by ext i; exact congrFun h0 (Sum.inl i)), by
      rw [M, fromBlocks_mulVec]
      ext i
      rcases i with i | i
      · simp only [zero_mulVec, zero_add, Sum.elim_inl, Sum.elim_comp_inr, mulVec_smul, hxl, Pi.smul_apply, smul_eq_mul]
        field_simp
      · simp only [zero_mulVec, add_zero, Sum.elim_inr, Sum.elim_comp_inl, Pi.smul_apply, smul_eq_mul]
        field_simp⟩
    have e1 : l₁ * nrm w ≤ nrm (fb n) := (le_div_iff₀ pw).1 (hl1.trans hlc)
    have e2 := solve_split hBw
    have e3 : (fb n ⬝ᵥ fb n) * nrm (fa n) ≤ nrm w + h * nrm (fb n) := by
      have : (fb n ⬝ᵥ fb n) • fa n = w + (-1 : ℝ) • Dz (fb n) := by
        have := e2; ext k; have := congrFun this k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
      have h3 := nrm_add w ((-1 : ℝ) • Dz (fb n))
      rw [← this, nrm_smul, nrm_smul, abs_of_nonneg (dot_nn _)] at h3
      have h4 := Dz_le hn (fb n)
      simp only [abs_neg, abs_one, one_mul] at h3
      linarith
    have e4 : fb n ⬝ᵥ fb n = nrm (fb n) * nrm (fb n) := by unfold nrm; rw [Real.mul_self_sqrt (dot_nn _)]
    have e5 : nrm w ≤ nrm (fb n) * (1 / l₁) := by rw [mul_one_div, le_div_iff₀ h0]; linarith
    rw [e4] at e3
    have e6 : nrm (fb n) * (nrm (fa n) * nrm (fb n)) ≤ nrm (fb n) * (1 / l₁ + h) := by nlinarith
    have := le_of_mul_le_mul_left e6 pb
    linarith
  · -- `1/l₁ ≤ ‖a‖‖b‖ + h`, from the eigenvector
    set x : Fin n → ℝ := u ∘ Sum.inl with hx
    set y : Fin n → ℝ := u ∘ Sum.inr with hy
    have h1 : B n *ᵥ x = l₁ • y := by
      ext i; have := congrFun hu (Sum.inr i)
      rw [M, fromBlocks_mulVec] at this; simp at this ⊢; exact this
    have h2 : (B n)ᵀ *ᵥ y = l₁ • x := by
      ext i; have := congrFun hu (Sum.inl i)
      rw [M, fromBlocks_mulVec] at this; simp at this ⊢; exact this
    have hy0 : y ≠ 0 := fun hz => hu0 (by
      rw [hz, mulVec_zero] at h2
      have e3 := (smul_eq_zero.1 h2.symm).resolve_left h0.ne'
      funext i
      rcases i with i | i
      · exact congrFun e3 i
      · exact congrFun hz i)
    have hxy : nrm x = nrm y := by
      have : l₁ * (y ⬝ᵥ y) = l₁ * (x ⬝ᵥ x) := by
        calc l₁ * (y ⬝ᵥ y) = y ⬝ᵥ (B n *ᵥ x) := by rw [h1, dotProduct_smul, smul_eq_mul]
          _ = ((B n)ᵀ *ᵥ y) ⬝ᵥ x := by rw [dotProduct_mulVec, mulVec_transpose]
          _ = _ := by rw [h2, smul_dotProduct, smul_eq_mul]
      unfold nrm; rw [mul_left_cancel₀ h0.ne' this]
    have py := nrm_pos hy0
    have e2 := solve_split h1
    have e3 : nrm y ≤ (nrm (fa n) * nrm (fb n) + h) * (l₁ * nrm y) := by
      calc nrm y = nrm ((fb n ⬝ᵥ (l₁ • y)) • fa n + Dz (l₁ • y)) := by rw [← e2, hxy]
        _ ≤ |fb n ⬝ᵥ (l₁ • y)| * nrm (fa n) + h * nrm (l₁ • y) := (nrm_add _ _).trans (by
            rw [nrm_smul]; exact add_le_add le_rfl (Dz_le hn _))
        _ ≤ nrm (fb n) * nrm (l₁ • y) * nrm (fa n) + h * nrm (l₁ • y) :=
            add_le_add (mul_le_mul_of_nonneg_right (nrm_dot _ _) (Real.sqrt_nonneg _)) le_rfl
        _ = _ := by rw [nrm_smul, abs_of_pos h0]; ring
    have e4 : 1 / l₁ ≤ nrm (fa n) * nrm (fb n) + h := by
      rw [div_le_iff₀ h0]
      have : 1 * nrm y ≤ (nrm (fa n) * nrm (fb n) + h) * l₁ * nrm y := by linarith
      exact le_of_mul_le_mul_right this py
    linarith

theorem lim_Sa : Tendsto (fun n : ℕ => (n : ℝ) * Sa n) atTop (𝓝 (16 * Real.log (4 / 3))) := by
  let f : ℕ → ℕ → ℝ := fun n k => if k < n then (n : ℝ) * (4 * (1 / 4 : ℝ) ^ k / (((k : ℝ) + 1) * (n + 1 - ((k : ℝ) + 1)))) else 0
  have e : (fun n : ℕ => (n : ℝ) * Sa n) = fun n => ∑' k, f n k := by
    funext n
    rw [tsum_eq_sum (s := range n) (fun k hk => if_neg (by simpa using hk)), Sa, mul_sum]
    exact sum_congr rfl fun k hk => (if_pos (mem_range.1 hk)).symm
  have hsum : HasSum (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ k / ((k : ℝ) + 1)) (16 * Real.log (4 / 3)) := by
    have := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / 4) (by rw [abs_of_pos] <;> norm_num)).mul_left 16
    convert this using 1
    · funext k; rw [pow_succ]; ring
    · rw [show (1 : ℝ) - 1 / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [e, ← hsum.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ => 4 * (1 / 4 : ℝ) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
  · have h1 := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-(k : ℝ))).const_mul (4 * (1 / 4 : ℝ) ^ k / ((k : ℝ) + 1))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    simp only [f]; rw [if_pos hn, show (n : ℝ) + 1 - ((k : ℝ) + 1) = n + -(k : ℝ) by ring]
    rw [div_mul_div_comm, mul_div_assoc', mul_comm (n : ℝ)]
  · simp only [f]
    split_ifs with h
    · have h1 := sub_nn h
      have h2 : (n : ℝ) ≤ ((k : ℝ) + 1) * (n + 1 - ((k : ℝ) + 1)) := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      have h3 : 0 < ((k : ℝ) + 1) * (n + 1 - ((k : ℝ) + 1)) := mul_pos (by positivity) (by linarith)
      have h4 : (0 : ℝ) ≤ 4 * (1 / 4 : ℝ) ^ k := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg n.cast_nonneg (div_nonneg h4 h3.le)), mul_div_assoc', div_le_iff₀ h3]
      nlinarith
    · rw [norm_zero]; positivity

theorem lim_Sb : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / 4 ^ n * Sb n) atTop (𝓝 (1 / 6)) := by
  let f : ℕ → ℕ → ℝ := fun n j => if j < n then (1 / 4 : ℝ) ^ (j + 1) * ((n : ℝ) / (n + -(j : ℝ)) * ((n : ℝ) / (2 * (n + (1 - (j : ℝ)) / 2)))) else 0
  have e : (fun n : ℕ => (n : ℝ) ^ 2 / 4 ^ n * Sb n) = fun n => ∑' k, f n k := by
    funext n
    rw [tsum_eq_sum (s := range n) (fun k hk => if_neg (by simpa using hk)), Sb, ← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [if_pos hj]
    have c : ((n - 1 - j : ℕ) : ℝ) = n - 1 - j := by
      rw [show n - 1 - j = n - (j + 1) by omega, Nat.cast_sub (by omega)]; push_cast; ring
    have h1 := sub_nn hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have p1 : (n : ℝ) + -(j : ℝ) ≠ 0 := by linarith
    have p2 : (n : ℝ) + (1 - (j : ℝ)) / 2 ≠ 0 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (0 : ℝ) < n + (1 - (j : ℝ)) / 2 := by linarith
      exact this.ne'
    have p3 : (4 : ℝ) ^ n = 4 ^ (n - 1 - j) * 4 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
    rw [c, p3, show (n : ℝ) - 1 - j + 1 = n + -(j : ℝ) by ring, show (n : ℝ) + 1 + (n + -(j : ℝ)) = 2 * (n + (1 - (j : ℝ)) / 2) by ring,
      _root_.one_div_pow]
    field_simp
  have hsum : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ (j + 1) * (1 * (1 / 2))) (1 / 6) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 8)
    convert this using 1
    · funext k; rw [pow_succ]; ring
    · norm_num
  rw [e, ← hsum.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun j => ?_) (Eventually.of_forall fun n j => ?_)
  · have h1 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-(j : ℝ))
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (2 * (n + (1 - (j : ℝ)) / 2))) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) ((1 - (j : ℝ)) / 2)).const_mul (1 / 2)
      rw [mul_one] at this
      refine this.congr fun n => ?_
      rw [div_mul_div_comm, one_mul]
    refine ((h1.mul h2).const_mul ((1 / 4 : ℝ) ^ (j + 1))).congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    simp only [f]; rw [if_pos hn]
  · simp only [f]
    split_ifs with h
    · have h1 := sub_nn h
      have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have q1 : (0 : ℝ) < n + -(j : ℝ) := by linarith
      have q2 : (0 : ℝ) < 2 * (n + (1 - (j : ℝ)) / 2) := by linarith
      have r1 : (n : ℝ) / (n + -(j : ℝ)) ≤ j + 1 := by rw [div_le_iff₀ q1]; nlinarith
      have r2 : (n : ℝ) / (2 * (n + (1 - (j : ℝ)) / 2)) ≤ 1 := by rw [div_le_iff₀ q2]; linarith
      have r3 : (j : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
      have r4 : (n : ℝ) / (n + -(j : ℝ)) * ((n : ℝ) / (2 * (n + (1 - (j : ℝ)) / 2))) ≤ 2 ^ (j + 1) * 1 :=
        mul_le_mul (r1.trans r3) r2 (div_nonneg hn0 q2.le) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (div_nonneg hn0 q1.le) (div_nonneg hn0 q2.le)))]
      calc _ ≤ (1 / 4 : ℝ) ^ (j + 1) * (2 ^ (j + 1) * 1) := mul_le_mul_of_nonneg_left r4 (by positivity)
        _ = _ := by rw [mul_one, ← mul_pow, ← pow_succ']; norm_num
    · rw [norm_zero]; positivity

/-- **The limit** `λ₁ 2ⁿ / n^{3/2} → √(3 / (8 ln(4/3)))`, where `λ₁(n)` is the least positive eigenvalue of `M n` -/
theorem limit_M (l : ℕ → ℝ) (hl : ∀ n, 1 ≤ n → IsLeast {x : ℝ | 0 < x ∧ ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = x • u} (l n)) :
    Tendsto (fun n : ℕ => l n * 2 ^ n / (n * √n)) atTop (𝓝 √(3 / (8 * Real.log (4 / 3)))) := by
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  -- the scaled product of the norms
  have h1 : Tendsto (fun n : ℕ => (n * √n / 2 ^ n) * (√(Sa n) * √(Sb n))) atTop (𝓝 √(16 * Real.log (4 / 3) * (1 / 6))) := by
    refine ((lim_Sa.mul lim_Sb).sqrt).congr fun n => ?_
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have ha : 0 ≤ Sa n := by
      have := dot_nn (fa n)
      have h2 : √(Sa n) = nrm (fa n) := (nrm_fa n).symm
      refine sum_nonneg fun k hk => ?_
      have := sub_nn (mem_range.1 hk)
      exact div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    have e4 : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
    rw [show (n : ℝ) * Sa n * ((n : ℝ) ^ 2 / 4 ^ n * Sb n) = (n * √n / 2 ^ n) ^ 2 * (Sa n * Sb n) by
      rw [div_pow, mul_pow, Real.sq_sqrt hn0, sq ((2 : ℝ) ^ n), e4]; ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul ha]
  have h2 : Tendsto (fun n : ℕ => (n * √n / 2 ^ n) * √(4 / (3 * ((n : ℝ) + 2)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ)))
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have a1 : √(4 / (3 * ((n : ℝ) + 2))) ≤ 1 := Real.sqrt_le_one.2 (by rw [div_le_one (by positivity)]; linarith)
    have a2 : (n : ℝ) * √n ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h
        have : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨hn0, by nlinarith⟩
        nlinarith
    calc _ ≤ (n * √n / 2 ^ n) * 1 := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right a2 (by positivity)
  have h3 : Tendsto (fun n : ℕ => (n * √n / 2 ^ n) * (1 / l n)) atTop (𝓝 √(16 * Real.log (4 / 3) * (1 / 6))) := by
    have : Tendsto (fun n : ℕ => (n * √n / 2 ^ n) * (1 / l n) - (n * √n / 2 ^ n) * (√(Sa n) * √(Sb n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ n * √n / 2 ^ n by positivity)]
      exact mul_le_mul_of_nonneg_left (two_sided hn (hl n hn)) (by positivity)
    have := this.add h1
    simpa using this
  have hc : √(16 * Real.log (4 / 3) * (1 / 6)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 := h3.inv₀ hc
  rw [← Real.sqrt_inv, show (16 * Real.log (4 / 3) * (1 / 6))⁻¹ = 3 / (8 * Real.log (4 / 3)) by field_simp; norm_num] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := (hl n hn).1.1
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn1
  field_simp

end QGVol
#print axioms QGVol.limit_M

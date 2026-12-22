import QGVolMat

/-! # Lower bound for all eigenvalues of the matrix -/

namespace QGVol
open Matrix Finset

noncomputable def ui (k i : ℕ) : ℝ := if k ≤ i then (-2) ^ (i - k) else 0

theorem ui_succ (k j : ℕ) : ui k (j + 1) + 2 * ui k j = if k = j + 1 then 1 else 0 := by
  unfold ui
  rcases lt_trichotomy k (j + 1) with h | h | h
  · rw [if_pos h.le, if_pos (Nat.lt_succ_iff.1 h), if_neg h.ne, Nat.succ_sub (Nat.lt_succ_iff.1 h), pow_succ]; ring
  · subst h; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

theorem vecMul_N {n : ℕ} (F : ℕ → ℝ) (j : Fin n) :
    ∑ i : Fin n, F i * N n i j = if 0 < (j : ℕ) then F (j - 1) else 0 := by
  simp only [N, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [sum_eq_single (⟨(j : ℕ) - 1, by omega⟩ : Fin n)]
    · rw [if_pos (by simp only []; omega)]
    · intro b _ hb
      refine if_neg fun h1 => hb (Fin.ext ?_)
      simp only []; omega
    · simp
  · exact sum_eq_zero fun i _ => if_neg (by omega)

/-- the inverse of `1 + 2N` -/
theorem Uinv_mul (n : ℕ) : (Matrix.of fun k i : Fin n => ui k i) * (1 + (2 : ℝ) • N n) = 1 := by
  ext k j
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [of_apply, vecMul_N (fun i => ui k i) j, one_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
  · rw [h, if_neg (lt_irrefl 0), mul_zero, add_zero]
    by_cases hk : k = j
    · subst hk; simp [ui, h]
    · have : ¬ (k : ℕ) ≤ 0 := fun h' => hk (Fin.ext (by omega))
      rw [if_neg hk, ui, if_neg this]
  · rw [if_pos h]
    have h1 := ui_succ k ((j : ℕ) - 1)
    rw [Nat.sub_add_cancel h] at h1
    rw [h1]; simp [Fin.ext_iff]

theorem geo1 (i m : ℕ) : ∑ k ∈ range m, (if k ≤ i then (4 : ℝ) ^ (i - k) else 0) ≤ (4 ^ (i + 1) - 1) / 3 := by
  induction i with
  | zero =>
    calc _ ≤ ∑ k ∈ range m, (if k = 0 then (1 : ℝ) else 0) := sum_le_sum fun k _ => by
          by_cases h : k = 0 <;> simp [h]
      _ ≤ _ := by rw [sum_ite_eq']; split_ifs <;> norm_num
  | succ i ih =>
    calc _ ≤ ∑ k ∈ range m, (4 * (if k ≤ i then (4 : ℝ) ^ (i - k) else 0) + if k = i + 1 then 1 else 0) :=
          sum_le_sum fun k _ => by
            rcases lt_trichotomy k (i + 1) with h | h | h
            · rw [if_pos h.le, if_pos (Nat.lt_succ_iff.1 h), if_neg h.ne, Nat.succ_sub (Nat.lt_succ_iff.1 h), pow_succ]
              linarith
            · subst h; simp
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
      _ ≤ 4 * ((4 ^ (i + 1) - 1) / 3) + 1 := by
          rw [sum_add_distrib, ← mul_sum]
          refine add_le_add (by linarith) ?_
          rw [sum_ite_eq']; split_ifs <;> norm_num
      _ = _ := by rw [pow_succ 4 (i + 1)]; ring

theorem geo2 (n m : ℕ) : ∑ i ∈ range n, ∑ k ∈ range m, (if k ≤ i then (4 : ℝ) ^ (i - k) else 0) ≤ (4 ^ (n + 1) - 4) / 9 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := geo1 n m
    have h2 : (4 : ℝ) ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by rw [pow_succ]; ring
    rw [h2]; linarith

/-- every eigenvalue of `M` has modulus at least `(3/4) n 2⁻ⁿ` -/
theorem M_lower (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (u : Fin n ⊕ Fin n → ℝ) (hu : u ≠ 0) (h : M n *ᵥ u = l • u) :
    3 / 4 * n / 2 ^ n ≤ |l| := by
  set x : Fin n → ℝ := u ∘ Sum.inl with hx
  set y : Fin n → ℝ := u ∘ Sum.inr with hy
  have h1 : B n *ᵥ x = l • y := by
    ext i; have := congrFun h (Sum.inr i)
    rw [M, fromBlocks_mulVec] at this; simp at this ⊢; exact this
  have h2 : (B n)ᵀ *ᵥ y = l • x := by
    ext i; have := congrFun h (Sum.inl i)
    rw [M, fromBlocks_mulVec] at this; simp at this ⊢; exact this
  have hl : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1 h2
    have e1 := eq_zero_of_mulVec_eq_zero (det_B_pos n).ne' h1
    have e2 := eq_zero_of_mulVec_eq_zero (M := (B n)ᵀ) (by rw [det_transpose]; exact (det_B_pos n).ne') h2
    refine hu (funext fun i => ?_)
    rcases i with i | i
    · exact congrFun e1 i
    · exact congrFun e2 i
  have hxy : x ⬝ᵥ x = y ⬝ᵥ y := by
    have : l * (y ⬝ᵥ y) = l * (x ⬝ᵥ x) := by
      calc l * (y ⬝ᵥ y) = y ⬝ᵥ (B n *ᵥ x) := by rw [h1, dotProduct_smul, smul_eq_mul]
        _ = ((B n)ᵀ *ᵥ y) ⬝ᵥ x := by rw [dotProduct_mulVec, mulVec_transpose]
        _ = _ := by rw [h2, smul_dotProduct, smul_eq_mul]
    exact (mul_left_cancel₀ hl this).symm
  have hxpos : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hu ?_
    have e1 := dotProduct_self_eq_zero.1 h0.symm
    have e2 := dotProduct_self_eq_zero.1 (hxy ▸ h0.symm)
    refine funext fun i => ?_
    rcases i with i | i
    · exact congrFun e1 i
    · exact congrFun e2 i
  let C : Fin n → Fin n → ℝ := fun k i => 2 * ui k i / (dO n k * dE n i)
  -- `x = l C y`
  have hC : ∀ k, x k = l * ∑ i, C k i * y i := by
    intro k
    let w : Fin n → ℝ := fun j => dO n j * x j
    have hw : diagonal (fun i : Fin n => dO n i) *ᵥ x = w := by ext i; rw [mulVec_diagonal]
    have e1 : (1 + (2 : ℝ) • N n) *ᵥ w = fun i : Fin n => 2 * l * y i / dE n i := by
      ext i
      have := congrFun h1 i
      rw [B_fac, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw, Pi.smul_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at this
      rw [eq_div_iff (dE_pos n i).ne']; linarith
    have e2 : w = (Matrix.of fun k i : Fin n => ui k i) *ᵥ fun i : Fin n => 2 * l * y i / dE n i := by
      rw [← e1, mulVec_mulVec, Uinv_mul, one_mulVec]
    have e3 : dO n k * x k = ∑ i : Fin n, ui k i * (2 * l * y i / dE n i) := congrFun e2 k
    have hk := (dO_pos k.2).ne'
    rw [mul_sum]
    have e4 : x k = (dO n k)⁻¹ * (dO n k * x k) := by field_simp
    rw [e4, e3, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi := (dE_pos n i).ne'
    simp only [C]; field_simp
  have hS : ∑ i : Fin n, ∑ k : Fin n, C k i ^ 2 ≤ 16 / 9 * 4 ^ n / n ^ 2 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have b1 : ∀ i k : Fin n, C k i ^ 2 ≤ 4 / n ^ 2 * (if (k : ℕ) ≤ i then (4 : ℝ) ^ ((i : ℕ) - k) else 0) := by
      intro i k
      simp only [C]
      rw [div_pow, mul_pow, mul_pow, dE_sq, dO_sq k.2]
      unfold ui
      split_ifs with hki
      · rw [← pow_mul, mul_comm ((i : ℕ) - k) 2, pow_mul]
        have a1 : (n : ℝ) ≤ ((k : ℕ) + 1) * (n + 1 - ((k : ℕ) + 1)) := by nlinarith [sub_nn k.2, (k : ℕ).cast_nonneg (α := ℝ)]
        have a2 : (n : ℝ) ≤ ((i : ℕ) + 1) * (n + 1 + ((i : ℕ) + 1)) := by nlinarith [(i : ℕ).cast_nonneg (α := ℝ)]
        have a3 : (n : ℝ) ^ 2 ≤ ((k : ℕ) + 1) * (n + 1 - ((k : ℕ) + 1)) * (((i : ℕ) + 1) * (n + 1 + ((i : ℕ) + 1))) := by
          rw [sq]; exact mul_le_mul a1 a2 hn0.le (hn0.le.trans a1)
        calc _ ≤ 2 ^ 2 * ((-2 : ℝ) ^ 2) ^ ((i : ℕ) - k) / n ^ 2 := by gcongr
          _ = _ := by norm_num; ring
      · simp
    calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, 4 / (n : ℝ) ^ 2 * (if (k : ℕ) ≤ i then (4 : ℝ) ^ ((i : ℕ) - k) else 0) :=
          sum_le_sum fun i _ => sum_le_sum fun k _ => b1 i k
      _ = 4 / (n : ℝ) ^ 2 * ∑ i ∈ range n, ∑ k ∈ range n, (if k ≤ i then (4 : ℝ) ^ (i - k) else 0) := by
          simp only [← mul_sum]
          rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range n, (if k ≤ i then (4 : ℝ) ^ (i - k) else 0)) n]
          simp only [← Fin.sum_univ_eq_sum_range (fun k => if k ≤ _ then (4 : ℝ) ^ (_ - k) else 0) n]
      _ ≤ 4 / (n : ℝ) ^ 2 * (4 ^ (n + 1) / 9) := by
          refine mul_le_mul_of_nonneg_left ((geo2 n n).trans ?_) (by positivity)
          linarith
      _ = _ := by rw [pow_succ]; ring
  have key : x ⬝ᵥ x ≤ l ^ 2 * (16 / 9 * 4 ^ n / n ^ 2) * (x ⬝ᵥ x) := by
    calc x ⬝ᵥ x = ∑ k, x k ^ 2 := by simp only [dotProduct, sq]
      _ ≤ ∑ k, l ^ 2 * ((∑ i, C k i ^ 2) * ∑ i, y i ^ 2) := sum_le_sum fun k _ => by
          rw [hC k, mul_pow]
          exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
      _ = l ^ 2 * (∑ i, ∑ k, C k i ^ 2) * (y ⬝ᵥ y) := by
          rw [← mul_sum, ← sum_mul, sum_comm, mul_assoc]; simp only [dotProduct, sq]
      _ ≤ _ := by
          rw [← hxy]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg _)) hxpos.le
  have hk2 : 1 ≤ l ^ 2 * (16 / 9 * 4 ^ n / n ^ 2) := by
    by_contra hlt
    have := mul_lt_mul_of_pos_right (not_le.1 hlt) hxpos
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg l) |>.2
  rw [sq_abs, div_pow, ← pow_mul, mul_comm n 2, pow_mul, div_le_iff₀ (by positivity)]
  have e : l ^ 2 * (16 / 9 * 4 ^ n / n ^ 2) = l ^ 2 * 4 ^ n * (16 / 9) / n ^ 2 := by ring
  rw [e, le_div_iff₀ (by positivity)] at hk2
  norm_num
  nlinarith

end QGVol
#print axioms QGVol.M_lower

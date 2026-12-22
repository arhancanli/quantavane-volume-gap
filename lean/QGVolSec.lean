import QGVolLow

/-! # The second eigenvalue: `λ₂ ≥ (√3/2) √(n+2)` -/

namespace QGVol
open Matrix Finset

/-- the inverse of `B`, `(B⁻¹)_{ki} = (-1)^{i-k} 2^{i-k+1} / √(k(n+1-k) i(n+1+i))` for `k ≤ i` -/
noncomputable def Ci (n : ℕ) (k i : ℕ) : ℝ := 2 * ui k i / (dO n k * dE n i)
/-- the rank one part `T_{ki} = a_k b_i` -/
noncomputable def va (n : ℕ) (k : ℕ) : ℝ := 2 * (-1 / 2) ^ k / dO n k
noncomputable def vb (n : ℕ) (i : ℕ) : ℝ := (-2) ^ i / dE n i

/-- `B x = z` gives `x = B⁻¹ z` -/
theorem solve {n : ℕ} {x z : Fin n → ℝ} (h1 : B n *ᵥ x = z) (k : Fin n) : x k = ∑ i : Fin n, Ci n k i * z i := by
  let w : Fin n → ℝ := fun j => dO n j * x j
  have hw : diagonal (fun i : Fin n => dO n i) *ᵥ x = w := by ext i; rw [mulVec_diagonal]
  have e1 : (1 + (2 : ℝ) • N n) *ᵥ w = fun i : Fin n => 2 * z i / dE n i := by
    ext i
    have := congrFun h1 i
    rw [B_fac, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw, Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at this
    rw [eq_div_iff (dE_pos n i).ne']; linarith
  have e2 : w = (Matrix.of fun k i : Fin n => ui k i) *ᵥ fun i : Fin n => 2 * z i / dE n i := by
    rw [← e1, mulVec_mulVec, Uinv_mul, one_mulVec]
  have e3 : dO n k * x k = ∑ i : Fin n, ui k i * (2 * z i / dE n i) := congrFun e2 k
  have hk := (dO_pos k.2).ne'
  have e4 : x k = (dO n k)⁻¹ * (dO n k * x k) := by field_simp
  rw [e4, e3, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := (dE_pos n i).ne'
  simp only [Ci]; field_simp

theorem geo3 (i : ℕ) : ∀ m : ℕ, ∑ k ∈ range m, (if i < k then (1 / 4 : ℝ) ^ (k - i) else 0) ≤ 1 / 3 := by
  induction i with
  | zero =>
    have : ∀ m : ℕ, ∑ k ∈ range (m + 1), (if 0 < k then (1 / 4 : ℝ) ^ (k - 0) else 0) = 1 / 3 - 1 / 3 * (1 / 4) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, if_pos (Nat.succ_pos m), Nat.sub_zero, pow_succ]; ring
    intro m
    rcases m with _ | m
    · simp
    · rw [this]; have : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
      linarith
  | succ i ih =>
    intro m
    rcases m with _ | m
    · simp
    · rw [sum_range_succ']
      refine le_trans (le_of_eq ?_) (ih m)
      rw [if_neg (by omega), add_zero]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : i < k
      · rw [if_pos h, if_pos (by omega), Nat.add_sub_add_right]
      · rw [if_neg h, if_neg (by omega)]

theorem Ci_sub {n : ℕ} (k i : Fin n) : Ci n k i - va n k * vb n i
    = if (i : ℕ) < k then -(va n k * vb n i) else 0 := by
  unfold Ci va vb ui
  have hk := (dO_pos k.2).ne'
  have hi := (dE_pos n i).ne'
  split_ifs with h1 h2 h2
  · omega
  · have : ((-2 : ℝ)) ^ (i : ℕ) = (-2) ^ ((i : ℕ) - k) * (-2) ^ (k : ℕ) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have e : ((-1 / 2 : ℝ)) ^ (k : ℕ) * (-2) ^ (k : ℕ) = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (-2 * (-2 : ℝ) ^ ((i : ℕ) - k)) * e
  · ring
  · omega

theorem va_sq {n : ℕ} (k : Fin n) : va n k ^ 2 = 4 * (1 / 4) ^ (k : ℕ) / (((k : ℕ) + 1) * (n + 1 - ((k : ℕ) + 1))) := by
  rw [va, div_pow, dO_sq k.2, mul_pow, ← pow_mul, mul_comm (k : ℕ) 2, pow_mul]; norm_num
theorem vb_sq (n i : ℕ) : vb n i ^ 2 = 4 ^ i / ((i + 1) * (n + 1 + (i + 1))) := by
  rw [vb, div_pow, dE_sq, ← pow_mul, mul_comm i 2, pow_mul]; norm_num

/-- `‖B⁻¹ - T‖²_HS ≤ 4/(3(n+2))` -/
theorem HS_diff (n : ℕ) (hn : 1 ≤ n) : ∑ i : Fin n, ∑ k : Fin n, (Ci n k i - va n k * vb n i) ^ 2 ≤ 4 / (3 * (n + 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have b1 : ∀ i k : Fin n, (Ci n k i - va n k * vb n i) ^ 2 ≤ 4 / (n * (n + 2)) * (if (i : ℕ) < k then (1 / 4 : ℝ) ^ ((k : ℕ) - i) else 0) := by
    intro i k
    rw [Ci_sub]
    split_ifs with h
    · rw [neg_sq, mul_pow, va_sq, vb_sq, div_mul_div_comm]
      have a1 : (n : ℝ) ≤ ((k : ℕ) + 1) * (n + 1 - ((k : ℕ) + 1)) := by nlinarith [sub_nn k.2, (k : ℕ).cast_nonneg (α := ℝ)]
      have a2 : (n : ℝ) + 2 ≤ ((i : ℕ) + 1) * (n + 1 + ((i : ℕ) + 1)) := by nlinarith [(i : ℕ).cast_nonneg (α := ℝ)]
      have e : (1 / 4 : ℝ) ^ (k : ℕ) * 4 ^ (i : ℕ) = (1 / 4) ^ ((k : ℕ) - i) := by
        have : (1 / 4 : ℝ) ^ (k : ℕ) = (1 / 4) ^ ((k : ℕ) - i) * (1 / 4) ^ (i : ℕ) := by rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc, ← mul_pow]; norm_num
      rw [mul_assoc, e, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul a1 a2 (by positivity) (hn0.le.trans a1))
    · simp
  calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, 4 / ((n : ℝ) * (n + 2)) * (if (i : ℕ) < k then (1 / 4 : ℝ) ^ ((k : ℕ) - i) else 0) :=
        sum_le_sum fun i _ => sum_le_sum fun k _ => b1 i k
    _ ≤ ∑ _i : Fin n, 4 / ((n : ℝ) * (n + 2)) * (1 / 3) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) < k then (1 / 4 : ℝ) ^ (k - i) else 0) n]
        exact mul_le_mul_of_nonneg_left (geo3 i n) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem cs_mat {n : ℕ} (D : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :
    ∑ k, (∑ i, D k i * z i) ^ 2 ≤ (∑ i, ∑ k, D k i ^ 2) * ∑ i, z i ^ 2 := by
  calc _ ≤ ∑ k, (∑ i, D k i ^ 2) * ∑ i, z i ^ 2 := sum_le_sum fun k _ => sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [← sum_mul, sum_comm]

/-- two orthogonal eigenvectors: the larger eigenvalue `l` satisfies `l² ≥ (3/4)(n+2)`. Here `(x,y)`, `(x',y')` are eigenvectors of
`M n` for `l₁ ≤ l` with `y ⟂ y'`; this covers a double eigenvalue as well -/
theorem second {n : ℕ} (hn : 1 ≤ n) {l₁ l : ℝ} (h0 : 0 < l₁) (hl : l₁ ≤ l) {x y x' y' : Fin n → ℝ}
    (hx : B n *ᵥ x = l₁ • y) (hy : (B n)ᵀ *ᵥ y = l₁ • x) (hx' : B n *ᵥ x' = l • y') (hy' : (B n)ᵀ *ᵥ y' = l • x')
    (hy0 : y ≠ 0) (hy0' : y' ≠ 0) (ho : y ⬝ᵥ y' = 0) : 3 / 4 * ((n : ℝ) + 2) ≤ l ^ 2 := by
  have hl0 : 0 < l := h0.trans_le hl
  have nrm : ∀ {m : ℝ} {p q : Fin n → ℝ}, m ≠ 0 → B n *ᵥ p = m • q → (B n)ᵀ *ᵥ q = m • p → p ⬝ᵥ p = q ⬝ᵥ q := by
    intro m p q hm e1 e2
    have : m * (q ⬝ᵥ q) = m * (p ⬝ᵥ p) := by
      calc m * (q ⬝ᵥ q) = q ⬝ᵥ (B n *ᵥ p) := by rw [e1, dotProduct_smul, smul_eq_mul]
        _ = ((B n)ᵀ *ᵥ q) ⬝ᵥ p := by rw [dotProduct_mulVec, mulVec_transpose]
        _ = _ := by rw [e2, smul_dotProduct, smul_eq_mul]
    exact (mul_left_cancel₀ hm this).symm
  have n1 := nrm h0.ne' hx hy
  have n2 := nrm hl0.ne' hx' hy'
  have ox : x ⬝ᵥ x' = 0 := by
    have : l₁ * (x ⬝ᵥ x') = l * (y ⬝ᵥ y') := by
      calc l₁ * (x ⬝ᵥ x') = ((B n)ᵀ *ᵥ y) ⬝ᵥ x' := by rw [hy, smul_dotProduct, smul_eq_mul]
        _ = y ⬝ᵥ (B n *ᵥ x') := by rw [dotProduct_mulVec, mulVec_transpose]
        _ = _ := by rw [hx', dotProduct_smul, smul_eq_mul]
    rw [ho, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left h0.ne'
  have pos : ∀ {v : Fin n → ℝ}, v ≠ 0 → 0 < v ⬝ᵥ v := fun {v} hv =>
    lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  have p1 := pos hy0
  have p2 := pos hy0'
  -- a combination `z = α y + β y'` orthogonal to `b`
  obtain ⟨α, β, hab, hb⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * (∑ i : Fin n, vb n i * y i) + β * (∑ i : Fin n, vb n i * y' i) = 0 := by
    by_cases h : ∑ i : Fin n, vb n i * y i = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h]; ring⟩
    · exact ⟨∑ i : Fin n, vb n i * y' i, -∑ i : Fin n, vb n i * y i, Or.inr (neg_ne_zero.2 h), by ring⟩
  set z : Fin n → ℝ := fun i => α * y i + β * y' i with hz
  set p : Fin n → ℝ := fun i => α / l₁ * x i + β / l * x' i with hp
  have hBp : B n *ᵥ p = z := by
    have : p = (α / l₁) • x + (β / l) • x' := by ext i; simp [hp]
    rw [this, mulVec_add, mulVec_smul, mulVec_smul, hx, hx', smul_smul, smul_smul, div_mul_cancel₀ _ h0.ne', div_mul_cancel₀ _ hl0.ne']
    ext i; simp [hz]
  have hzb : ∑ i : Fin n, vb n i * z i = 0 := by
    rw [← hb, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hz]; ring
  have hpD : ∀ k, p k = ∑ i : Fin n, (Ci n k i - va n k * vb n i) * z i := by
    intro k
    rw [solve hBp k]
    have : ∑ i : Fin n, va n k * vb n i * z i = 0 := by
      simp only [mul_assoc]; rw [← mul_sum, hzb, mul_zero]
    simp only [sub_mul, sum_sub_distrib]; rw [this, sub_zero]
  have hle : ∑ k, p k ^ 2 ≤ 4 / (3 * ((n : ℝ) + 2)) * ∑ i, z i ^ 2 := by
    calc _ = ∑ k : Fin n, (∑ i : Fin n, (Ci n k i - va n k * vb n i) * z i) ^ 2 := sum_congr rfl fun k _ => by rw [← hpD k]
      _ ≤ _ := cs_mat (fun k i : Fin n => Ci n k i - va n k * vb n i) z
      _ ≤ _ := mul_le_mul_of_nonneg_right (HS_diff n hn) (sum_nonneg fun i _ => sq_nonneg _)
  have expand : ∀ (a b : ℝ) (v w : Fin n → ℝ), v ⬝ᵥ w = 0 → ∑ i, (a * v i + b * w i) ^ 2 = a ^ 2 * (v ⬝ᵥ v) + b ^ 2 * (w ⬝ᵥ w) := by
    intro a b v w h
    have : ∑ i, (a * v i + b * w i) ^ 2 = a ^ 2 * (v ⬝ᵥ v) + b ^ 2 * (w ⬝ᵥ w) + 2 * a * b * (v ⬝ᵥ w) := by
      simp only [dotProduct, mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, h]; ring
  rw [show ∑ k, p k ^ 2 = (α / l₁) ^ 2 * (x ⬝ᵥ x) + (β / l) ^ 2 * (x' ⬝ᵥ x') from expand _ _ _ _ ox,
    show ∑ k, z k ^ 2 = α ^ 2 * (y ⬝ᵥ y) + β ^ 2 * (y' ⬝ᵥ y') from expand _ _ _ _ ho, n1, n2] at hle
  set Z := α ^ 2 * (y ⬝ᵥ y) + β ^ 2 * (y' ⬝ᵥ y') with hZ
  have hZpos : 0 < Z := by
    rcases hab with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) p1) (mul_nonneg (sq_nonneg _) p2.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) p1.le) (mul_pos (by positivity) p2)
  have hge : Z / l ^ 2 ≤ (α / l₁) ^ 2 * (y ⬝ᵥ y) + (β / l) ^ 2 * (y' ⬝ᵥ y') := by
    have : (α / l) ^ 2 ≤ (α / l₁) ^ 2 := by
      rw [div_pow, div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ h0.le hl 2)
    calc Z / l ^ 2 = (α / l) ^ 2 * (y ⬝ᵥ y) + (β / l) ^ 2 * (y' ⬝ᵥ y') := by rw [hZ]; field_simp
      _ ≤ _ := by gcongr
  have h5 := hge.trans hle
  rw [div_le_iff₀ (by positivity)] at h5
  have h6 : 1 ≤ 4 / (3 * ((n : ℝ) + 2)) * l ^ 2 := by
    by_contra hlt
    have := mul_lt_mul_of_pos_right (not_le.1 hlt) hZpos
    nlinarith
  have hn2 : (0 : ℝ) < 3 * (n + 2) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hn2] at h6
  linarith

/-- if `l₁ < l` are positive eigenvalues of `M n`, then `l ≥ (√3/2) √(n+2)` -/
theorem second' {n : ℕ} (hn : 1 ≤ n) {l₁ l : ℝ} (h0 : 0 < l₁) (hl : l₁ < l) {u u' : Fin n ⊕ Fin n → ℝ}
    (hu0 : u ≠ 0) (hu0' : u' ≠ 0) (hu : M n *ᵥ u = l₁ • u) (hu' : M n *ᵥ u' = l • u') : √3 / 2 * √((n : ℝ) + 2) ≤ l := by
  have hl0 : 0 < l := h0.trans hl
  have sp : ∀ {m : ℝ} {v : Fin n ⊕ Fin n → ℝ}, m ≠ 0 → v ≠ 0 → M n *ᵥ v = m • v →
      B n *ᵥ (v ∘ Sum.inl) = m • (v ∘ Sum.inr) ∧ (B n)ᵀ *ᵥ (v ∘ Sum.inr) = m • (v ∘ Sum.inl) ∧ v ∘ Sum.inr ≠ 0 := by
    intro m v hm hv h
    have e1 : B n *ᵥ (v ∘ Sum.inl) = m • (v ∘ Sum.inr) := by
      ext i; have := congrFun h (Sum.inr i)
      rw [M, fromBlocks_mulVec] at this; simpa using this
    have e2 : (B n)ᵀ *ᵥ (v ∘ Sum.inr) = m • (v ∘ Sum.inl) := by
      ext i; have := congrFun h (Sum.inl i)
      rw [M, fromBlocks_mulVec] at this; simpa using this
    refine ⟨e1, e2, fun hz => hv ?_⟩
    rw [hz, mulVec_zero] at e2
    have e3 := (smul_eq_zero.1 e2.symm).resolve_left hm
    funext i
    rcases i with i | i
    · exact congrFun e3 i
    · exact congrFun hz i
  obtain ⟨a1, a2, a3⟩ := sp h0.ne' hu0 hu
  obtain ⟨b1, b2, b3⟩ := sp hl0.ne' hu0' hu'
  have ho : (u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr) = 0 := by
    have : l₁ ^ 2 * ((u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr)) = l ^ 2 * ((u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr)) := by
      calc l₁ ^ 2 * ((u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr)) = l₁ * ((B n *ᵥ (u ∘ Sum.inl)) ⬝ᵥ (u' ∘ Sum.inr)) := by
            rw [a1, smul_dotProduct, smul_eq_mul]; ring
        _ = l₁ * ((u ∘ Sum.inl) ⬝ᵥ ((B n)ᵀ *ᵥ (u' ∘ Sum.inr))) := by rw [dotProduct_mulVec, vecMul_transpose]
        _ = l * ((l₁ • (u ∘ Sum.inl)) ⬝ᵥ (u' ∘ Sum.inl)) := by rw [b2, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
        _ = l * ((u ∘ Sum.inr) ⬝ᵥ (B n *ᵥ (u' ∘ Sum.inl))) := by rw [← a2, dotProduct_mulVec, mulVec_transpose]
        _ = _ := by rw [b1, dotProduct_smul, smul_eq_mul]; ring
    have h3 : (l ^ 2 - l₁ ^ 2) * ((u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr)) = 0 := by linarith
    refine (mul_eq_zero.1 h3).resolve_left ?_
    have : 0 < l ^ 2 - l₁ ^ 2 := by nlinarith
    exact this.ne'
  have h := second hn h0 hl.le a1 a2 b1 b2 a3 b3 ho
  refine le_of_sq_le_sq_pos hl0 ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  linarith
where
  le_of_sq_le_sq_pos {a b : ℝ} (hb : 0 < b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
    by_contra hlt
    have := not_le.1 hlt
    nlinarith

end QGVol
#print axioms QGVol.second
#print axioms QGVol.second'

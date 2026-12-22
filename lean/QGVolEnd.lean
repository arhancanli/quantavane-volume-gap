import QGVolDet
import QGVolLim
import QGVolVol

/-! # The statements of the text for `Q` and for the volume operator, collected -/

namespace QGVol
open Complex Matrix Finset Filter Topology

/-- the smallest non-zero eigenvalue of the volume operator on gauge invariant vectors is `2 √λ₁` -/
theorem vol_least {n : ℕ} (hn : 1 ≤ n) {l₁ : ℝ} (h : IsLeast (posEig n) l₁) :
    IsLeast {x : ℝ | 0 < x ∧ ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Vol tang (spins n) *ᵥ v = (x : ℂ) • v} (2 * √l₁) := by
  constructor
  · obtain ⟨⟨h0, v, hv0, hv, hQ⟩, _⟩ := h
    refine ⟨by positivity, v, hv0, hv, ?_⟩
    have := Vol_eig _ _ hQ
    rwa [abs_of_pos h0] at this
  · rintro x ⟨hx, v, hv0, hv, hV⟩
    set q := Qop tang (spins n) with hq
    have h4 : (16 : ℂ) • (q *ᵥ (q *ᵥ v)) = ((x : ℂ) ^ 4) • v := by
      have e1 : (Vol tang (spins n) ^ 4) *ᵥ v = ((x : ℂ) ^ 4) • v := by
        rw [show Vol tang (spins n) ^ 4 = Vol tang (spins n) * (Vol tang (spins n) * (Vol tang (spins n) * Vol tang (spins n))) by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
        simp only [← mulVec_mulVec, hV, mulVec_smul, smul_smul]
        congr 1; ring
      rw [(Vol_spec tang (spins n)).2, QBR_eq, conjTranspose_smul, Qop_herm, ← hq, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mulVec, ← mulVec_mulVec] at e1
      rw [← e1]; congr 1
      simp only [star_mul', star_neg, RCLike.star_def, Complex.conj_I, map_ofNat]
      linear_combination (16 : ℂ) * I_sq
    have key : ∃ w : Idx (spins n) → ℂ, w ≠ 0 ∧ Inv (spins n) w ∧ q *ᵥ w = ((x ^ 2 / 4 : ℝ) : ℂ) • w := by
      by_cases hw : (4 : ℂ) • (q *ᵥ v) + ((x : ℂ) ^ 2) • v = 0
      · have e : q *ᵥ v = ((-(x ^ 2 / 4) : ℝ) : ℂ) • v := by
          have : q *ᵥ v = (1 / 4 : ℂ) • ((4 : ℂ) • (q *ᵥ v) + ((x : ℂ) ^ 2) • v) - ((x : ℂ) ^ 2 / 4) • v := by module
          rw [this, hw]; push_cast; module
        have := Q_symm hn ⟨v, hv0, hv, e⟩
        rwa [neg_neg] at this
      · refine ⟨_, hw, ?_, ?_⟩
        · have m1 : q *ᵥ v ∈ InvSp (spins n) := Q_mem hn v hv
          exact (InvSp (spins n)).add_mem ((InvSp (spins n)).smul_mem _ m1) ((InvSp (spins n)).smul_mem _ hv)
        · rw [mulVec_add, mulVec_smul, mulVec_smul]
          have : (4 : ℂ) • (q *ᵥ (q *ᵥ v)) = (1 / 4 : ℂ) • ((16 : ℂ) • (q *ᵥ (q *ᵥ v))) := by module
          rw [this, h4]; push_cast; module
    have := h.2 ⟨by positivity, key⟩
    have h5 : √l₁ ≤ x / 2 := (Real.sqrt_le_left (by positivity)).2 (by linarith)
    linarith

/-- the second eigenvalue: positive eigenvalues of `Q` above the smallest one are at least `(√3/2) √(n+2)` -/
theorem Q_second {n : ℕ} (hn : 1 ≤ n) {l₁ l : ℝ} (h1 : l₁ ∈ posEig n) (h : l ∈ posEig n) (hl : l₁ < l) :
    √3 / 2 * √((n : ℝ) + 2) ≤ l := by
  obtain ⟨u, hu0, hu⟩ := (tang_iff hn l₁).1 h1.2
  obtain ⟨u', hu0', hu'⟩ := (tang_iff hn l).1 h.2
  exact second' hn h1.1 hl hu0 hu0' hu hu'

/-- `λ₁ 2ⁿ / n^{3/2} → √(3/(8 ln(4/3)))` for the smallest positive eigenvalue `λ₁(n)` of `Q` -/
theorem Q_limit (l : ℕ → ℝ) (hl : ∀ n, 1 ≤ n → IsLeast (posEig n) (l n)) :
    Tendsto (fun n : ℕ => l n * 2 ^ n / (n * √n)) atTop (𝓝 √(3 / (8 * Real.log (4 / 3)))) := by
  refine limit_M l fun n hn => ?_
  have : posEig n = {x : ℝ | 0 < x ∧ ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = x • u} := by
    ext x; exact and_congr_right fun _ => tang_iff hn x
  rw [← this]; exact hl n hn

/-- **Theorem 1 of the text**, except the limit (`Q_limit`) -/
theorem theorem1 (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℂ (InvSp (spins n)) = 2 * n ∧
    ‖LinearMap.det (Qinv hn)‖ = (n.factorial : ℝ) ^ 2 * (2 * n + 1).factorial / ((n + 1) * 4 ^ n) ∧
    ∃ l₁ : ℝ, IsLeast (posEig n) l₁ ∧ 3 / 4 * n / 2 ^ n ≤ l₁ ∧ l₁ ≤ n * √(2 * n + 1) / 2 ^ n ∧
      (∀ l ∈ posEig n, l₁ < l → √3 / 2 * √((n : ℝ) + 2) ≤ l) ∧
      IsLeast {x : ℝ | 0 < x ∧ ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Vol tang (spins n) *ᵥ v = (x : ℂ) • v} (2 * √l₁) := by
  obtain ⟨h1, l₁, h2, h3, h4⟩ := main_full n hn
  exact ⟨h1, det_Q hn, l₁, h2, h3, h4, fun l hl hlt => Q_second hn h2.1 hl hlt, vol_least hn h2⟩

end QGVol
#print axioms QGVol.theorem1
#print axioms QGVol.Q_limit

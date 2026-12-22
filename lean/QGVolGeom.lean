import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The five tangents and their signs -/

namespace QGVol

/-- `ε(IKL) = sgn det(t_I, t_K, t_L)` -/
noncomputable def eps {N : ℕ} (t : Fin N → Fin 3 → ℝ) (I K L : Fin N) : ℝ :=
  ((SignType.sign (Matrix.det (Matrix.of ![t I, t K, t L])) : SignType) : ℝ)

/-- the tangents `(0,0,-1), (1,0,0), (-1,-1,2), (-1,1,1), (0,1,0)` -/
def tang : Fin 5 → Fin 3 → ℝ := ![![0, 0, -1], ![1, 0, 0], ![-1, -1, 2], ![-1, 1, 1], ![0, 1, 0]]

theorem eps_pos {N : ℕ} {t : Fin N → Fin 3 → ℝ} {I K L : Fin N} (h : 0 < Matrix.det (Matrix.of ![t I, t K, t L])) :
    eps t I K L = 1 := by simp [eps, sign_pos h]
theorem eps_neg {N : ℕ} {t : Fin N → Fin 3 → ℝ} {I K L : Fin N} (h : Matrix.det (Matrix.of ![t I, t K, t L]) < 0) :
    eps t I K L = -1 := by simp [eps, sign_neg h]

theorem tang_eps : eps tang 0 1 2 = 1 ∧ eps tang 0 1 3 = -1 ∧ eps tang 0 1 4 = -1 ∧ eps tang 0 2 3 = 1 ∧ eps tang 0 2 4 = 1 ∧
    eps tang 0 3 4 = 1 ∧ eps tang 1 2 3 = -1 ∧ eps tang 1 2 4 = -1 ∧ eps tang 1 3 4 = -1 ∧ eps tang 2 3 4 = -1 := by
  refine ⟨eps_pos ?_, eps_neg ?_, eps_neg ?_, eps_pos ?_, eps_pos ?_, eps_pos ?_, eps_neg ?_, eps_neg ?_, eps_neg ?_, eps_neg ?_⟩ <;>
    norm_num [tang, Matrix.det_fin_three]

/-- the tangents positively span: `2 t_1 + t_2 + t_3 + t_5 = 0` -/
theorem tang_rel : ∀ a, 2 * tang 0 a + tang 1 a + tang 2 a + tang 4 a = 0 := by
  intro a; fin_cases a <;> norm_num [tang]

/-- `σ(IKL)` for the four triples without the last edge -/
noncomputable def sig (e : Fin 5 → Fin 5 → Fin 5 → ℝ) (I K L : Fin 5) : ℝ := e I K L - e I K 4 + e I L 4 - e K L 4

theorem tang_sig : sig (eps tang) 0 1 2 = 4 ∧ sig (eps tang) 0 1 3 = 2 ∧ sig (eps tang) 0 2 3 = 2 ∧ sig (eps tang) 1 2 3 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tang_eps
  simp only [sig, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  norm_num

end QGVol
#print axioms QGVol.tang_sig

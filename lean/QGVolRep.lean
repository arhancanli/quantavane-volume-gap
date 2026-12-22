import QGVolTri
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The spin matrices and the tensor product -/

namespace QGVol
open Complex Matrix Finset

/-- `J_+` in the basis `|k⟩`, `k = 0, …, d`, `m = d/2 - k`, spin `d/2` -/
noncomputable def up (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun i k =>
  if (k : ℕ) = i + 1 then ((√(((i : ℕ) + 1) * (d - (i : ℕ))) : ℝ) : ℂ) else 0

/-- `J_z` -/
noncomputable def hz (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  diagonal fun k => (d : ℂ) / 2 - (k : ℕ)

/-- the spin matrices `J_x, J_y, J_z` of spin `d/2` -/
noncomputable def spinM (d : ℕ) : Fin 3 → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  ![(1 / 2 : ℂ) • (up d + (up d)ᴴ), (-I / 2) • (up d - (up d)ᴴ), hz d]

theorem up_sum {d : ℕ} (i : Fin (d + 1)) (g : ℕ → ℂ) :
    ∑ k : Fin (d + 1), up d i k * g k = ((√(((i : ℕ) + 1) * (d - (i : ℕ))) : ℝ) : ℂ) * g (i + 1) := by
  simp only [up, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) + 1 then
    ((√(((i : ℕ) + 1) * (d - (i : ℕ))) : ℝ) : ℂ) * g k else 0) (d + 1), sum_ite_eq']
  split_ifs with h
  · rfl
  · have h2 : (i : ℕ) = d := by have := i.2; simp at h; omega
    simp [h2]

theorem up_mul_H (d : ℕ) : up d * (up d)ᴴ = diagonal fun i : Fin (d + 1) => ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℝ) : ℂ) := by
  have hnn : ∀ i : Fin (d + 1), (0 : ℝ) ≤ ((i : ℕ) + 1) * (d - (i : ℕ)) := fun i => by
    have : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    exact mul_nonneg (by positivity) (by linarith)
  ext i k
  rw [Matrix.mul_apply]
  have e : ∀ l : Fin (d + 1), (up d)ᴴ l k
      = (fun l : ℕ => if l = (k : ℕ) + 1 then ((√(((k : ℕ) + 1) * (d - (k : ℕ))) : ℝ) : ℂ) else 0) l := by
    intro l
    simp only [conjTranspose_apply, up]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  simp only [e]
  refine (up_sum i (fun l : ℕ => if l = (k : ℕ) + 1 then ((√(((k : ℕ) + 1) * (d - (k : ℕ))) : ℝ) : ℂ) else 0)).trans ?_
  rw [diagonal_apply]
  beta_reduce
  by_cases h : i = k
  · subst h
    rw [if_pos rfl, if_pos rfl, ← ofReal_mul, Real.mul_self_sqrt (hnn i)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext (by omega))), mul_zero]

theorem up_H_mul (d : ℕ) : (up d)ᴴ * up d = diagonal fun i : Fin (d + 1) => (((i : ℕ) * (d + 1 - (i : ℕ)) : ℝ) : ℂ) := by
  ext i k
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, up]
  by_cases h : i = k
  · subst h
    rw [if_pos rfl]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [sum_eq_zero, h0]
      · simp
      · intro l _; rw [if_neg (by omega), mul_zero]
    · have hi := i.2
      rw [sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (d + 1))]
      · have h1 : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
        have h2 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℕ) - 1 := by rw [Nat.cast_sub h0]; simp
        have h3 : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 i.2
        rw [if_pos h1]
        change starRingEnd ℂ _ * _ = _
        rw [Complex.conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt, h2]
        · congr 1; ring
        · rw [h2]; exact mul_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) (i : ℕ))]) (by linarith)
      · intro l _ hl
        rw [if_neg (fun h' => hl (Fin.ext (by simp only []; omega))), star_zero, zero_mul]
      · simp
  · rw [if_neg h]
    refine sum_eq_zero fun l _ => ?_
    by_cases h1 : (i : ℕ) = l + 1
    · rw [if_neg (show ¬ (k : ℕ) = l + 1 from fun h2 => h (Fin.ext (by omega))), mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

theorem hz_up (d : ℕ) : hz d * up d = up d * hz d + up d := by
  ext i k
  rw [hz, diagonal_mul, Matrix.add_apply, mul_diagonal]
  unfold up
  split_ifs with h
  · rw [h]; push_cast; ring
  · ring

theorem hz_H (d : ℕ) : (hz d)ᴴ = hz d := by
  rw [hz, diagonal_conjTranspose]; congr 1; funext k
  simp

theorem hz_dn (d : ℕ) : hz d * (up d)ᴴ = (up d)ᴴ * hz d - (up d)ᴴ := by
  have := congrArg conjTranspose (hz_up d)
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_mul, hz_H] at this
  rw [this]; abel

theorem up_comm (d : ℕ) : up d * (up d)ᴴ = (up d)ᴴ * up d + (2 : ℂ) • hz d := by
  rw [up_mul_H, up_H_mul, hz, ← diagonal_smul, diagonal_add]
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem spinM_su2 (d : ℕ) : Su2 (spinM d) := by
  have h1 := hz_up d; have h2 := hz_dn d; have h3 := up_comm d
  constructor
  · change ((1 / 2 : ℂ) • (up d + (up d)ᴴ)) * ((-I / 2) • (up d - (up d)ᴴ)) - ((-I / 2) • (up d - (up d)ᴴ)) * ((1 / 2 : ℂ) • (up d + (up d)ᴴ)) = I • hz d
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, h3]; module
  · change ((-I / 2) • (up d - (up d)ᴴ)) * hz d - hz d * ((-I / 2) • (up d - (up d)ᴴ)) = I • ((1 / 2 : ℂ) • (up d + (up d)ᴴ))
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, h1, h2]; module
  · change hz d * ((1 / 2 : ℂ) • (up d + (up d)ᴴ)) - ((1 / 2 : ℂ) • (up d + (up d)ᴴ)) * hz d = I • ((-I / 2) • (up d - (up d)ᴴ))
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h1, h2, smul_smul]
    rw [show I * (-I / 2) = 1 / 2 by linear_combination (-1 / 2) * I_sq]; module

/-- the Casimir operator is `j(j+1) = ((d+1)/2)² - 1/4` -/
theorem spinM_cas (d : ℕ) : dot (spinM d) (spinM d) = ((((d : ℂ) + 1) / 2) ^ 2 - 1 / 4) • (1 : Matrix _ _ ℂ) := by
  have e : dot (spinM d) (spinM d) = (1 / 2 : ℂ) • (up d * (up d)ᴴ + (up d)ᴴ * up d) + hz d * hz d := by
    change ((1 / 2 : ℂ) • (up d + (up d)ᴴ)) * ((1 / 2 : ℂ) • (up d + (up d)ᴴ)) + ((-I / 2) • (up d - (up d)ᴴ)) * ((-I / 2) • (up d - (up d)ᴴ)) + hz d * hz d = _
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_smul]
    rw [show -I / 2 * (-I / 2) = -(1 / 4) by linear_combination (1 / 4) * I_sq]; module
  rw [e, up_mul_H, up_H_mul, hz, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul, diagonal_add, ← diagonal_one, ← diagonal_smul]
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem spinM_herm (d : ℕ) (a : Fin 3) : (spinM d a)ᴴ = spinM d a := by
  fin_cases a
  · change ((1 / 2 : ℂ) • (up d + (up d)ᴴ))ᴴ = (1 / 2 : ℂ) • (up d + (up d)ᴴ)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm ((up d)ᴴ) (up d)]
    congr 1; simp
  · change ((-I / 2) • (up d - (up d)ᴴ))ᴴ = (-I / 2) • (up d - (up d)ᴴ)
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      show star (-I / 2) = I / 2 by simp]
    module
  · exact hz_H d

theorem spinM_half {d : ℕ} (hd : d = 1) : Half (spinM d) := by
  subst hd
  constructor
  · intro i; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [spinM, up, hz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> norm_num
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [spinM, up, hz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> norm_num

/-! ## the tensor product -/

/-- index set of the product basis of `⊗ V_{d I}` -/
abbrev Idx {N : ℕ} (d : Fin N → ℕ) : Type := ∀ I, Fin (d I + 1)

section act
variable {N : ℕ} {d : Fin N → ℕ}

/-- the operator `1 ⊗ … ⊗ A ⊗ … ⊗ 1` with `A` in place `K` -/
def act (d : Fin N → ℕ) (K : Fin N) (A : Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ) : Matrix (Idx d) (Idx d) ℂ :=
  fun x y => if ∀ L, L ≠ K → x L = y L then A (x K) (y K) else 0

theorem act_mulVec (K : Fin N) (A : Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ) (f : Idx d → ℂ) (x : Idx d) :
    (act d K A *ᵥ f) x = ∑ k, A (x K) k * f (Function.update x K k) := by
  symm
  refine Fintype.sum_of_injective (fun k => Function.update x K k) (Function.update_injective x K) _ _ ?_ ?_
  · intro y hy
    have : ¬ ∀ L, L ≠ K → x L = y L := fun h => hy ⟨y K, by
      funext L
      by_cases hL : L = K
      · subst hL; simp
      · simp [hL, h L hL]⟩
    simp only [act]; rw [if_neg this, zero_mul]
  · intro k
    have : ∀ L, L ≠ K → x L = Function.update x K k L := fun L hL => by simp [hL]
    simp only [act]; rw [if_pos this, Function.update_self]

theorem mat_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {A C : Matrix ι ι ℂ} (h : ∀ f, A *ᵥ f = C *ᵥ f) : A = C :=
  Matrix.toLin'.injective (LinearMap.ext fun f => by simpa using h f)

theorem act_mul (K : Fin N) (A C : Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ) :
    act d K (A * C) = act d K A * act d K C := by
  refine mat_ext fun f => funext fun x => ?_
  rw [← mulVec_mulVec]
  simp only [act_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_assoc _ _ _

theorem act_one (K : Fin N) : act d K 1 = 1 := by
  refine mat_ext fun f => funext fun x => ?_
  rw [act_mulVec, one_mulVec, sum_eq_single (x K)]
  · simp
  · intro k _ hk; rw [one_apply_ne hk.symm, zero_mul]
  · simp

/-- `A ↦ 1 ⊗ … ⊗ A ⊗ … ⊗ 1` as a homomorphism of algebras -/
noncomputable def actHom (d : Fin N → ℕ) (K : Fin N) :
    Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ →ₐ[ℂ] Matrix (Idx d) (Idx d) ℂ :=
  AlgHom.ofLinearMap
    { toFun := act d K
      map_add' := fun A C => by ext x y; simp only [act, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun c A => by ext x y; simp only [act, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    (act_one K) (act_mul K)

theorem actHom_apply (K : Fin N) (A : Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ) : actHom d K A = act d K A := rfl

theorem act_comm {K L : Fin N} (h : K ≠ L) (A : Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ)
    (C : Matrix (Fin (d L + 1)) (Fin (d L + 1)) ℂ) : act d K A * act d L C = act d L C * act d K A := by
  refine mat_ext fun f => funext fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [act_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [Function.update_comm h]; ring

theorem act_herm (K : Fin N) {A : Matrix (Fin (d K + 1)) (Fin (d K + 1)) ℂ} (h : Aᴴ = A) : (act d K A)ᴴ = act d K A := by
  ext x y
  simp only [conjTranspose_apply, act]
  have e : (∀ L, L ≠ K → y L = x L) ↔ ∀ L, L ≠ K → x L = y L :=
    ⟨fun h L hL => (h L hL).symm, fun h L hL => (h L hL).symm⟩
  by_cases h1 : ∀ L, L ≠ K → x L = y L
  · rw [if_pos h1, if_pos (e.2 h1), ← conjTranspose_apply, h]
  · rw [if_neg h1, if_neg (fun h2 => h1 (e.1 h2)), star_zero]
end act

theorem Su2.map {R R' : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R') {A : Fin 3 → R}
    (h : Su2 A) : Su2 (fun a => f (A a)) :=
  ⟨by simp only [← map_mul, ← map_sub, ← map_smul, h.h01], by simp only [← map_mul, ← map_sub, ← map_smul, h.h12],
    by simp only [← map_mul, ← map_sub, ← map_smul, h.h20]⟩

theorem Half.map {R R' : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R') {A : Fin 3 → R}
    (h : Half A) : Half (fun a => f (A a)) :=
  ⟨fun i => by simp only [← map_mul, h.sq, map_smul, map_one],
    by simp only [← map_mul, ← map_smul, h.h01], by simp only [← map_mul, ← map_smul, h.h12],
    by simp only [← map_mul, ← map_smul, h.h20], by simp only [← map_mul, ← map_smul, h.h10],
    by simp only [← map_mul, ← map_smul, h.h21], by simp only [← map_mul, ← map_smul, h.h02]⟩

/-- `J_K^a`: the spin matrix `a` of edge `K`, on the tensor product of the spins `d_I / 2` -/
noncomputable def Jop {N : ℕ} (d : Fin N → ℕ) (K : Fin N) (a : Fin 3) : Matrix (Idx d) (Idx d) ℂ :=
  act d K (spinM (d K) a)

section J
variable {N : ℕ} (d : Fin N → ℕ)
theorem Jop_su2 (K : Fin N) : Su2 (Jop d K) := (spinM_su2 (d K)).map (actHom d K)
theorem Jop_comm {K L : Fin N} (h : K ≠ L) (a b : Fin 3) : Jop d K a * Jop d L b = Jop d L b * Jop d K a := act_comm h _ _
theorem Jop_herm (K : Fin N) (a : Fin 3) : (Jop d K a)ᴴ = Jop d K a := act_herm K (spinM_herm _ a)
theorem Jop_half {K : Fin N} (h : d K = 1) : Half (Jop d K) := (spinM_half h).map (actHom d K)
theorem Jop_cas (K : Fin N) :
    dot (Jop d K) (Jop d K) = ((((d K : ℂ) + 1) / 2) ^ 2 - 1 / 4) • (1 : Matrix (Idx d) (Idx d) ℂ) := by
  have := congrArg (actHom d K) (spinM_cas (d K))
  rw [map_smul, map_one] at this
  rw [← this]
  simp only [dot, map_add, map_mul]; rfl
end J

end QGVol
#print axioms QGVol.Jop_cas
#print axioms QGVol.Jop_half

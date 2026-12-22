import QGVolStep
import QGVolMat
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # The path `o_1, e_1, o_2, e_2, …` generated from one vector -/

namespace QGVol
open Complex Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def yc (n s : ℕ) : ℝ := wk n (s + 1) / 2
noncomputable def xc (n s : ℕ) : ℝ := st n (s + 1) / 4

theorem yc_pos {n s : ℕ} (h : s < n) : 0 < yc n s := by
  have := sub_nn h
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.2 (mul_pos (by linarith) (by positivity)))) two_pos
theorem xc_pos {n s : ℕ} (h : s + 1 < n) : 0 < xc n s := by
  have := sub_nn h; push_cast at this
  exact div_pos (Real.sqrt_pos.2 (mul_pos (mul_pos (by positivity) (by linarith)) (by positivity))) four_pos
theorem yc_sq {n s : ℕ} (h : s < n) : yc n s ^ 2 = (s + 1) ^ 2 * ((n + 1) ^ 2 - (s + 1) ^ 2) / 16 := by
  have := sub_nn h
  rw [yc, wk, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by positivity))]; ring
theorem xc_sq {n s : ℕ} (h : s + 1 < n) :
    xc n s ^ 2 = (s + 1) * (s + 2) * (n - (s + 1)) * (n + 1 + (s + 1)) / 16 := by
  have := sub_nn h; push_cast at this
  rw [xc, st, div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))]; ring

omit [DecidableEq ι] in
theorem flip {Z : Matrix ι ι ℂ} {v : ι → ℂ} {c : ℝ} (hc : c ≠ 0) (hv : v ≠ 0)
    (h : Z *ᵥ (Z *ᵥ v) = (c : ℂ) ^ 2 • v) :
    Z *ᵥ v = (c : ℂ) • ((c : ℂ)⁻¹ • Z *ᵥ v) ∧ Z *ᵥ ((c : ℂ)⁻¹ • Z *ᵥ v) = (c : ℂ) • v ∧ (c : ℂ)⁻¹ • Z *ᵥ v ≠ 0 := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h2 : Z *ᵥ ((c : ℂ)⁻¹ • Z *ᵥ v) = (c : ℂ) • v := by
    rw [mulVec_smul, h, smul_smul]; congr 1; field_simp
  refine ⟨by rw [smul_smul, mul_inv_cancel₀ hc', one_smul], h2, fun h0 => ?_⟩
  rw [h0, mulVec_zero] at h2
  exact (smul_ne_zero hc' hv) h2.symm

/-- `o_{s+1}` for `s = 0, 1, …` -/
noncomputable def ov (n : ℕ) (X Y : Matrix ι ι ℂ) (w : ι → ℂ) : ℕ → ι → ℂ
  | 0 => w
  | s + 1 => ((xc n s : ℝ) : ℂ)⁻¹ • X *ᵥ (((yc n s : ℝ) : ℂ)⁻¹ • Y *ᵥ ov n X Y w s)
/-- `e_{s+1}` for `s = 0, 1, …` -/
noncomputable def ev (n : ℕ) (X Y : Matrix ι ι ℂ) (w : ι → ℂ) (s : ℕ) : ι → ℂ :=
  ((yc n s : ℝ) : ℂ)⁻¹ • Y *ᵥ ov n X Y w s

section chain
variable {n : ℕ} {S P Q R D : Fin 3 → Matrix ι ι ℂ} (h : Sys n S P Q R D) {w : ι → ℂ}
  (hw : St S P Q R D (-(3 / 4)) w) (hw0 : w ≠ 0)

local notation "X" => triple S P Q
local notation "Y" => triple S (fun i => P i + Q i) R
local notation "o" => ov n (triple S P Q) (triple S (fun i => P i + Q i) R) w
local notation "e" => ev n (triple S P Q) (triple S (fun i => P i + Q i) R) w

include h in
theorem e_of_o {s : ℕ} (hs : s < n) (h1 : St S P Q R D (-((2 * s + 3) / 4)) (o s)) (h2 : o s ≠ 0) :
    St S P Q R D ((2 * s + 1) / 4) (e s) ∧ e s ≠ 0 ∧ Y *ᵥ o s = (yc n s : ℂ) • e s ∧ Y *ᵥ e s = (yc n s : ℂ) • o s := by
  have k := flip (yc_pos hs).ne' h2 (Z := Y) (by
    rw [h.Y_sq h1]; congr 1
    have := congrArg (fun x : ℝ => (x : ℂ)) (yc_sq hs)
    push_cast at this; rw [this]; ring)
  refine ⟨?_, k.2.2, k.1, k.2.1⟩
  have := (h.Y_st h1).smul ((yc n s : ℂ)⁻¹)
  rwa [show -(-((2 * (s : ℂ) + 3) / 4)) - 1 / 2 = (2 * s + 1) / 4 by ring] at this

include h in
theorem o_of_e {s : ℕ} (hs : s + 1 < n) (h1 : St S P Q R D ((2 * s + 1) / 4) (e s)) (h2 : e s ≠ 0) :
    St S P Q R D (-((2 * (s + 1 : ℕ) + 3) / 4)) (o (s + 1)) ∧ o (s + 1) ≠ 0 ∧
      X *ᵥ e s = (xc n s : ℂ) • o (s + 1) ∧ X *ᵥ o (s + 1) = (xc n s : ℂ) • e s := by
  have k := flip (xc_pos hs).ne' h2 (Z := X) (by
    rw [h.X_sq h1]; congr 1
    have := congrArg (fun x : ℝ => (x : ℂ)) (xc_sq hs)
    push_cast at this; rw [this]; ring)
  refine ⟨?_, k.2.2, k.1, k.2.1⟩
  have := (h.X_st h1).smul ((xc n s : ℂ)⁻¹)
  rw [show -((2 * (s : ℂ) + 1) / 4) - 1 = -((2 * (s + 1 : ℕ) + 3) / 4) by push_cast; ring] at this
  exact this

include h hw hw0 in
theorem o_st : ∀ s, s < n → St S P Q R D (-((2 * s + 3) / 4)) (o s) ∧ o s ≠ 0
  | 0, _ => ⟨by simpa [ov] using hw, hw0⟩
  | s + 1, hs => by
    obtain ⟨h1, h2⟩ := o_st s (by omega)
    obtain ⟨h3, h4, _, _⟩ := e_of_o h (by omega) h1 h2
    obtain ⟨h5, h6, _, _⟩ := o_of_e h hs h3 h4
    exact ⟨h5, h6⟩

include h hw hw0 in
theorem e_all {s : ℕ} (hs : s < n) : St S P Q R D ((2 * s + 1) / 4) (e s) ∧ e s ≠ 0 ∧
    Y *ᵥ o s = (yc n s : ℂ) • e s ∧ Y *ᵥ e s = (yc n s : ℂ) • o s :=
  e_of_o h hs (o_st h hw hw0 s hs).1 (o_st h hw hw0 s hs).2

include h hw hw0 in
theorem o_all {s : ℕ} (hs : s + 1 < n) : X *ᵥ e s = (xc n s : ℂ) • o (s + 1) ∧ X *ᵥ o (s + 1) = (xc n s : ℂ) • e s :=
  (o_of_e h hs (e_all h hw hw0 (by omega)).1 (e_all h hw hw0 (by omega)).2.1).2.2

include h hw in
theorem X_first : X *ᵥ o 0 = 0 := by
  refine herm_sq_zero h.X_herm ?_
  have := h.X_sq hw
  rw [show ov n (triple S P Q) (triple S (fun i => P i + Q i) R) w 0 = w from rfl, this]
  norm_num

include h hw hw0 in
theorem X_last {s : ℕ} (hs : s + 1 = n) : X *ᵥ e s = 0 := by
  refine herm_sq_zero h.X_herm ?_
  rw [h.X_sq (e_all h hw hw0 (by omega)).1, ← hs]
  push_cast
  rw [show ((2 * ((s : ℂ) + 1) + 1) ^ 2 / 4 - (2 * ((2 * s + 1) / 4) + 1) ^ 2) = 0 by ring]
  simp

theorem band_row {V : Type*} [AddCommGroup V] [Module ℂ V] (i : Fin n) (f : ℕ → V) :
    ∑ j : Fin n, ((B n i j : ℝ) : ℂ) • f j
      = (wk n ((i : ℕ) + 1) : ℂ) • f i + if (i : ℕ) + 1 < n then (st n ((i : ℕ) + 1) : ℂ) • f (i + 1) else 0 := by
  have e1 : ∀ j : Fin n, ((B n i j : ℝ) : ℂ) • f j = (if (j : ℕ) = i then (wk n ((i : ℕ) + 1) : ℂ) • f j else 0)
      + if (j : ℕ) = i + 1 then (st n ((i : ℕ) + 1) : ℂ) • f j else 0 := by
    intro j
    unfold B
    by_cases h1 : (j : ℕ) = i
    · rw [if_pos h1, if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : (j : ℕ) = i + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, ofReal_zero, zero_smul, add_zero]
  simp only [e1]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = (i : ℕ) then (wk n ((i : ℕ) + 1) : ℂ) • f j else 0)
      + if j = (i : ℕ) + 1 then (st n ((i : ℕ) + 1) : ℂ) • f j else 0) n, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

theorem band_col {V : Type*} [AddCommGroup V] [Module ℂ V] (j : Fin n) (f : ℕ → V) :
    ∑ i : Fin n, ((B n i j : ℝ) : ℂ) • f i
      = (wk n ((j : ℕ) + 1) : ℂ) • f j + if 0 < (j : ℕ) then (st n (((j : ℕ) - 1 : ℕ) + 1) : ℂ) • f (j - 1) else 0 := by
  have e1 : ∀ i : Fin n, ((B n i j : ℝ) : ℂ) • f i = (if (i : ℕ) = j then (wk n ((i : ℕ) + 1) : ℂ) • f i else 0)
      + if (i : ℕ) = j - 1 then (if 0 < (j : ℕ) then (st n ((i : ℕ) + 1) : ℂ) • f i else 0) else 0 := by
    intro i
    unfold B
    by_cases h1 : (j : ℕ) = i
    · rw [if_pos h1, if_pos h1.symm]
      by_cases h2 : (i : ℕ) = j - 1
      · rw [if_pos h2, if_neg (by omega), add_zero]
      · rw [if_neg h2, add_zero]
    · rw [if_neg h1, if_neg (show ¬ (i : ℕ) = j from fun h => h1 h.symm), zero_add]
      by_cases h2 : (j : ℕ) = i + 1
      · rw [if_pos h2, if_pos (by omega), if_pos (by omega)]
      · rw [if_neg h2, ofReal_zero, zero_smul]
        by_cases h3 : (i : ℕ) = j - 1
        · rw [if_pos h3, if_neg (by omega)]
        · rw [if_neg h3]
  simp only [e1]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i = (j : ℕ) then (wk n (i + 1) : ℂ) • f i else 0)
      + if i = (j : ℕ) - 1 then (if 0 < (j : ℕ) then (st n (i + 1) : ℂ) • f i else 0) else 0) n,
    sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 j.2), if_pos (mem_range.2 (by omega))]

include h hw hw0 in
theorem Q_o (j : Fin n) : ((4 : ℂ) • X + (2 : ℂ) • Y) *ᵥ o j = ∑ i : Fin n, ((B n i j : ℝ) : ℂ) • e i := by
  rw [band_col, add_mulVec, smul_mulVec, smul_mulVec, (e_all h hw hw0 j.2).2.2.1]
  have h1 : (wk n ((j : ℕ) + 1) : ℂ) = 2 * (yc n j : ℂ) := by unfold yc; push_cast; ring
  rw [h1]
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [h0, X_first h hw, if_neg (lt_irrefl 0)]; module
  · rw [if_pos h0]
    obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨j - 1, by omega⟩
    have hj := j.2
    rw [hk] at hj ⊢
    rw [(o_all h hw hw0 hj).2, Nat.add_sub_cancel]
    have h2 : (st n ((k : ℕ) + 1) : ℂ) = 4 * (xc n k : ℂ) := by unfold xc; push_cast; ring
    rw [h2]; module

include h hw hw0 in
theorem Q_e (i : Fin n) : ((4 : ℂ) • X + (2 : ℂ) • Y) *ᵥ e i = ∑ j : Fin n, ((B n i j : ℝ) : ℂ) • o j := by
  rw [band_row, add_mulVec, smul_mulVec, smul_mulVec, (e_all h hw hw0 i.2).2.2.2]
  have h1 : (wk n ((i : ℕ) + 1) : ℂ) = 2 * (yc n i : ℂ) := by unfold yc; push_cast; ring
  rw [h1]
  split_ifs with h0
  · have h2 : (st n ((i : ℕ) + 1) : ℂ) = 4 * (xc n i : ℂ) := by unfold xc; push_cast; ring
    rw [(o_all h hw hw0 h0).1, h2]; module
  · rw [X_last h hw hw0 (by have := i.2; omega)]; module

include h hw hw0 in
theorem path_indep : LinearIndependent ℂ (Sum.elim (fun j : Fin n => o j) (fun i : Fin n => e i)) := by
  refine Module.End.eigenvectors_linearIndependent' (mulVecLin (dot S P + dot S Q))
    (Sum.elim (fun j : Fin n => -((2 * ((j : ℕ) : ℂ) + 3) / 4)) (fun i : Fin n => (2 * ((i : ℕ) : ℂ) + 1) / 4)) ?_ _ ?_
  · have key : ∀ a b : ℕ, -((2 * (a : ℂ) + 3) / 4) ≠ (2 * (b : ℂ) + 1) / 4 := by
      intro a b hab
      have : ((2 * a + 3 + (2 * b + 1) : ℕ) : ℂ) = 0 := by push_cast; linear_combination (-4) * hab
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    rintro (a | a) (b | b) hab
    · simp only [Sum.elim_inl] at hab
      have : ((a : ℕ) : ℂ) = (b : ℕ) := by linear_combination (-2) * hab
      exact congrArg Sum.inl (Fin.ext (Nat.cast_injective this))
    · exact absurd hab (key a b)
    · exact absurd hab.symm (key b a)
    · simp only [Sum.elim_inr] at hab
      have : ((a : ℕ) : ℂ) = (b : ℕ) := by linear_combination 2 * hab
      exact congrArg Sum.inr (Fin.ext (Nat.cast_injective this))
  · rintro (a | a)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (o_st h hw hw0 a a.2).1.ev, (o_st h hw hw0 a a.2).2⟩
    · exact ⟨Module.End.mem_eigenspace_iff.2 (e_all h hw hw0 a.2).1.ev, (e_all h hw hw0 a.2).2.1⟩

include h hw hw0 in
/-- every eigenvector of the matrix `M` gives an eigenvector of `4X + 2Y` of total spin zero -/
theorem transfer {l : ℝ} {u : Fin n ⊕ Fin n → ℝ} (hu : u ≠ 0) (hM : M n *ᵥ u = l • u) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (∀ a, (S a + P a + Q a + R a + D a) *ᵥ v = 0) ∧
      ((4 : ℂ) • X + (2 : ℂ) • Y) *ᵥ v = (l : ℂ) • v := by
  refine ⟨∑ j : Fin n, (u (Sum.inl j) : ℂ) • o j + ∑ i : Fin n, (u (Sum.inr i) : ℂ) • e i, fun h0 => hu ?_, fun a => ?_, ?_⟩
  · have := Fintype.linearIndependent_iff.1 (path_indep h hw hw0) (fun k => (u k : ℂ)) (by
      rw [Fintype.sum_sum_type]; simpa using h0)
    funext k; exact_mod_cast this k
  · rw [mulVec_add, mulVec_sum, mulVec_sum, sum_eq_zero, sum_eq_zero, add_zero]
    · intro i _; rw [mulVec_smul, (e_all h hw hw0 i.2).1.inv, smul_zero]
    · intro j _; rw [mulVec_smul, (o_st h hw hw0 j j.2).1.inv, smul_zero]
  · have h1 : ∀ i, ∑ j, ((B n i j : ℝ) : ℂ) * (u (Sum.inl j) : ℂ) = (l : ℂ) * (u (Sum.inr i) : ℂ) := by
      intro i; have := congrFun hM (Sum.inr i)
      rw [M, fromBlocks_mulVec] at this
      have h2 : ∑ j, B n i j * u (Sum.inl j) = l * u (Sum.inr i) := by simpa [mulVec, dotProduct] using this
      exact_mod_cast h2
    have h3 : ∀ j, ∑ i, ((B n i j : ℝ) : ℂ) * (u (Sum.inr i) : ℂ) = (l : ℂ) * (u (Sum.inl j) : ℂ) := by
      intro j; have := congrFun hM (Sum.inl j)
      rw [M, fromBlocks_mulVec] at this
      have h2 : ∑ i, B n i j * u (Sum.inr i) = l * u (Sum.inl j) := by simpa [mulVec, dotProduct] using this
      exact_mod_cast h2
    rw [mulVec_add, mulVec_sum, mulVec_sum]
    simp only [mulVec_smul, Q_o h hw hw0, Q_e h hw hw0, smul_sum, smul_smul]
    rw [sum_comm, sum_comm (f := fun i j => ((u (Sum.inr i) : ℂ) * ((B n i j : ℝ) : ℂ)) • o j)]
    simp only [← sum_smul, mul_comm (u _ : ℂ) (B n _ _ : ℂ), h1, h3]
    rw [smul_add, smul_sum, smul_sum, add_comm]
    simp only [smul_smul]
end chain

end QGVol
#print axioms QGVol.transfer

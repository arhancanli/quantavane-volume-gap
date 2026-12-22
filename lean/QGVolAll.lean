import QGVolChain
import QGVolLow
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The path spans all vectors of total spin zero -/

namespace QGVol
open Complex Matrix Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_pos' {v : ι → ℂ} (hv : v ≠ 0) : 0 < star v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_star_self_nonneg v) (fun h => hv (dotProduct_star_self_eq_zero.1 h.symm))

omit [DecidableEq ι] in
theorem herm_dot {Z : Matrix ι ι ℂ} (h : Zᴴ = Z) (v : ι → ℂ) : star v ⬝ᵥ (Z * Z) *ᵥ v = star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, h, mulVec_mulVec]

theorem nonneg_of_mul_pos {a b : ℂ} (h : 0 ≤ a * b) (hb : 0 < b) : 0 ≤ a := by
  obtain ⟨hb1, hb2⟩ := Complex.lt_def.1 hb
  obtain ⟨h1, h2⟩ := Complex.le_def.1 h
  simp only [zero_re, zero_im, mul_re, mul_im] at hb1 hb2 h1 h2
  rw [← hb2, mul_zero] at h1 h2
  refine Complex.le_def.2 ⟨?_, ?_⟩
  · simp only [zero_re]
    by_contra hlt
    have := mul_neg_of_neg_of_pos (not_le.1 hlt) hb1
    linarith
  · simp only [zero_im]
    have : a.im * b.re = 0 := by linarith
    exact ((mul_eq_zero.1 this).resolve_right hb1.ne').symm

omit [DecidableEq ι] in
theorem nonneg_of_smul {v : ι → ℂ} (hv : v ≠ 0) {c : ℝ} (h : 0 ≤ star v ⬝ᵥ ((c : ℂ) • v)) : 0 ≤ c := by
  rw [dotProduct_smul, smul_eq_mul] at h
  have h2 := nonneg_of_mul_pos h (star_pos' hv)
  exact_mod_cast h2

omit [DecidableEq ι] in
theorem sq_nonneg' {Z : Matrix ι ι ℂ} (h : Zᴴ = Z) {v : ι → ℂ} (hv : v ≠ 0) {c : ℝ} (h2 : Z *ᵥ (Z *ᵥ v) = (c : ℂ) • v) : 0 ≤ c := by
  refine nonneg_of_smul hv ?_
  rw [← h2, mulVec_mulVec, herm_dot h]; exact dotProduct_star_self_nonneg _

theorem dot_nonneg {A : Fin 3 → Matrix ι ι ℂ} (h : ∀ a, (A a)ᴴ = A a) (v : ι → ℂ) : 0 ≤ star v ⬝ᵥ dot A A *ᵥ v := by
  simp only [dot, add_mulVec, dotProduct_add, herm_dot (h _)]
  exact add_nonneg (add_nonneg (dotProduct_star_self_nonneg _) (dotProduct_star_self_nonneg _)) (dotProduct_star_self_nonneg _)

theorem dot_zero {A : Fin 3 → Matrix ι ι ℂ} (h : ∀ a, (A a)ᴴ = A a) {v : ι → ℂ} (h2 : dot A A *ᵥ v = 0) (a : Fin 3) :
    A a *ᵥ v = 0 := by
  have h3 : star v ⬝ᵥ dot A A *ᵥ v = 0 := by rw [h2, dotProduct_zero]
  simp only [dot, add_mulVec, dotProduct_add, herm_dot (h _)] at h3
  have p : ∀ a, 0 ≤ star (A a *ᵥ v) ⬝ᵥ (A a *ᵥ v) := fun a => dotProduct_star_self_nonneg _
  have h4 := (add_eq_zero_iff_of_nonneg (add_nonneg (p 0) (p 1)) (p 2)).1 h3
  have h5 := (add_eq_zero_iff_of_nonneg (p 0) (p 1)).1 h4.1
  fin_cases a
  · exact dotProduct_star_self_eq_zero.1 h5.1
  · exact dotProduct_star_self_eq_zero.1 h5.2
  · exact dotProduct_star_self_eq_zero.1 h4.2

section
variable {n : ℕ} {S P Q R D : Fin 3 → Matrix ι ι ℂ} (h : Sys n S P Q R D) {w : ι → ℂ}
  (hw : St S P Q R D (-(3 / 4)) w) (hw0 : w ≠ 0)

local notation "X" => triple S P Q
local notation "Y" => triple S (fun i => P i + Q i) R
local notation "o" => ov n (triple S P Q) (triple S (fun i => P i + Q i) R) w
local notation "e" => ev n (triple S P Q) (triple S (fun i => P i + Q i) R) w

include h in
theorem Y_herm : (Y)ᴴ = Y :=
  triple_herm h.sS (fun a => by rw [conjTranspose_add, h.sP, h.sQ]) h.sR h.LS h.RS h.RL

include h in
/-- the possible eigenvalues of `S·(P+Q)` below `-1/4` -/
theorem mu_o : ∀ k : ℕ, ∀ s : ℝ, -1 < s → s < k → ∀ v : ι → ℂ, v ≠ 0 → St S P Q R D ((-((2 * s + 3) / 4) : ℝ) : ℂ) v →
    ∃ j : ℕ, j < n ∧ s = j := by
  intro k
  induction k with
  | zero =>
    intro s hs1 hs2 v hv hst
    have hX : 0 ≤ s * (s + 1) * (n - s) * (n + s + 1) / 16 := sq_nonneg' h.X_herm hv (by
      rw [h.X_sq hst]; congr 1; push_cast; ring)
    have hs2' : s < 0 := by simpa using hs2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 0 < -s * (s + 1) * (n - s) * (n + s + 1) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  | succ k ih =>
    intro s hs1 hs2 v hv hst
    push_cast at hs2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hXs : X *ᵥ (X *ᵥ v) = ((s * (s + 1) * (n - s) * (n + s + 1) / 16 : ℝ) : ℂ) • v := by
      rw [h.X_sq hst]; congr 1; push_cast; ring
    have hX := sq_nonneg' h.X_herm hv hXs
    have hY : 0 ≤ (s + 1) ^ 2 * ((n + 1) ^ 2 - (s + 1) ^ 2) / 16 := sq_nonneg' (Y_herm h) hv (by
      rw [h.Y_sq hst]; congr 1; push_cast; ring)
    have hsn : s ≤ n := by
      by_contra hlt
      have hlt := not_le.1 hlt
      have : 0 < (s + 1) ^ 2 * ((s + 1) ^ 2 - (n + 1) ^ 2) := mul_pos (pow_pos (by linarith) 2) (by nlinarith)
      linarith
    have hsn' : s ≠ n := by
      intro hs
      have hL := h.L_sq hst
      have e1 : dot (fun a => P a - Q a) (fun a => P a - Q a)
          = (2 : ℂ) • dot P P + (2 : ℂ) • dot Q Q - dot (fun a => P a + Q a) (fun a => P a + Q a) := by
        simp only [dot, mul_add, add_mul, mul_sub, sub_mul]; module
      have e2 := dot_nonneg (A := fun a => P a - Q a) (fun a => by rw [conjTranspose_sub, h.sP, h.sQ]) v
      rw [e1, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, h.cP, h.cQ, hL, smul_mulVec, smul_mulVec, one_mulVec] at e2
      have : 0 ≤ -(n + 5 / 4 : ℝ) := nonneg_of_smul hv (by
        convert e2 using 2
        rw [hs]; push_cast; module)
      linarith
    have hslt : s < n := lt_of_le_of_ne hsn hsn'
    have hs0 : 0 ≤ s := by
      by_contra hlt
      have hlt := not_le.1 hlt
      have : 0 < -s * (s + 1) * (n - s) * (n + s + 1) :=
        mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
      linarith
    rcases hs0.eq_or_lt with hs0 | hs0
    · have : (0 : ℝ) < n := by linarith
      exact ⟨0, by exact_mod_cast this, by rw [← hs0]; simp⟩
    · -- one step down: `X` then `Y`
      have p1 : 0 < s * (s + 1) * (n - s) * (n + s + 1) / 16 :=
        div_pos (mul_pos (mul_pos (mul_pos hs0 (by linarith)) (by linarith)) (by linarith)) (by norm_num)
      have hv1 : X *ᵥ v ≠ 0 := fun h0 => by
        rw [h0, mulVec_zero] at hXs
        exact smul_ne_zero (by exact_mod_cast p1.ne') hv hXs.symm
      have st1 := h.X_st hst
      have p2 : 0 < s ^ 2 * ((n + 1) ^ 2 - s ^ 2) / 16 :=
        div_pos (mul_pos (pow_pos hs0 2) (by nlinarith)) (by norm_num)
      have hYs : Y *ᵥ (Y *ᵥ (X *ᵥ v)) = ((s ^ 2 * ((n + 1) ^ 2 - s ^ 2) / 16 : ℝ) : ℂ) • (X *ᵥ v) := by
        rw [h.Y_sq st1]; congr 1; push_cast; ring
      have hv2 : Y *ᵥ (X *ᵥ v) ≠ 0 := fun h0 => by
        rw [h0, mulVec_zero] at hYs
        exact smul_ne_zero (by exact_mod_cast p2.ne') hv1 hYs.symm
      have st2 := h.Y_st st1
      obtain ⟨j, hj, hsj⟩ := ih (s - 1) (by linarith) (by linarith) _ hv2 (by
        convert st2 using 1; push_cast; ring)
      have e3 : s = (j + 1 : ℕ) := by push_cast; linarith
      refine ⟨j + 1, ?_, e3⟩
      rw [e3] at hslt; exact_mod_cast hslt

include h in
/-- all possible eigenvalues of `S·(P+Q)` on vectors of total spin zero -/
theorem mu_all {μ : ℝ} {v : ι → ℂ} (hv : v ≠ 0) (hst : St S P Q R D (μ : ℂ) v) :
    (∃ j : ℕ, j < n ∧ μ = -((2 * j + 3) / 4)) ∨ ∃ j : ℕ, j < n ∧ μ = (2 * j + 1) / 4 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases lt_trichotomy μ (-1 / 4) with h1 | h1 | h1
  · obtain ⟨k, hk⟩ := exists_nat_gt (-(4 * μ + 3) / 2)
    obtain ⟨j, hj, hs⟩ := mu_o h k (-(4 * μ + 3) / 2) (by linarith) hk v hv (by convert hst using 2; ring)
    exact Or.inl ⟨j, hj, by linarith⟩
  · exfalso
    have hL := h.L_sq hst
    have e2 := dot_nonneg (A := fun a => P a + Q a) (fun a => by rw [conjTranspose_add, h.sP, h.sQ]) v
    rw [hL] at e2
    have : (0 : ℝ) ≤ -1 / 4 := nonneg_of_smul hv (by
      convert e2 using 3
      rw [h1]; push_cast; norm_num)
    linarith
  · -- `Y` maps this case to the first one
    set s := (4 * μ - 1) / 2 with hs
    have hs1 : -1 < s := by rw [hs]; linarith
    have hX : 0 ≤ (s + 1) * (s + 2) * (n - s - 1) * (n + s + 2) / 16 := sq_nonneg' h.X_herm hv (by
      rw [h.X_sq hst]; congr 1; rw [hs]; push_cast; ring)
    have hsn : s ≤ n - 1 := by
      by_contra hlt
      have hlt := not_le.1 hlt
      have : 0 < (s + 1) * (s + 2) * (s + 1 - n) * (n + s + 2) :=
        mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
      linarith
    have p2 : 0 < (s + 1) ^ 2 * ((n + 1) ^ 2 - (s + 1) ^ 2) / 16 :=
      div_pos (mul_pos (pow_pos (by linarith) 2) (by nlinarith)) (by norm_num)
    have hYs : Y *ᵥ (Y *ᵥ v) = (((s + 1) ^ 2 * ((n + 1) ^ 2 - (s + 1) ^ 2) / 16 : ℝ) : ℂ) • v := by
      rw [h.Y_sq hst]; congr 1; rw [hs]; push_cast; ring
    have hv2 : Y *ᵥ v ≠ 0 := fun h0 => by
      rw [h0, mulVec_zero] at hYs
      exact smul_ne_zero (by exact_mod_cast p2.ne') hv hYs.symm
    obtain ⟨k, hk⟩ := exists_nat_gt s
    obtain ⟨j, hj, hsj⟩ := mu_o h k s hs1 hk _ hv2 (by
      convert h.Y_st hst using 1; rw [hs]; push_cast; ring)
    exact Or.inr ⟨j, hj, by rw [← hsj, hs]; ring⟩

variable (huniq : ∀ v, St S P Q R D (-(3 / 4)) v → ∃ c : ℂ, v = c • w)
include h hw hw0 huniq

/-- the joint eigenspaces have dimension one -/
theorem mult_one : ∀ s, s < n → (∀ v, St S P Q R D (-((2 * s + 3) / 4)) v → ∃ c : ℂ, v = c • o s) ∧
    ∀ v, St S P Q R D ((2 * s + 1) / 4) v → ∃ c : ℂ, v = c • e s := by
  have step : ∀ s, s < n → (∀ v, St S P Q R D (-((2 * s + 3) / 4)) v → ∃ c : ℂ, v = c • o s) →
      ∀ v, St S P Q R D ((2 * s + 1) / 4) v → ∃ c : ℂ, v = c • e s := by
    intro s hs ho v hv
    obtain ⟨c, hc⟩ := ho (Y *ᵥ v) (by convert h.Y_st hv using 1; ring)
    have hy : ((yc n s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (yc_pos hs).ne'
    have e1 : Y *ᵥ (Y *ᵥ v) = ((yc n s : ℝ) : ℂ) ^ 2 • v := by
      rw [h.Y_sq hv]; congr 1
      have := congrArg (fun x : ℝ => (x : ℂ)) (yc_sq hs)
      push_cast at this; rw [this]; ring
    rw [hc, mulVec_smul, (e_all h hw hw0 hs).2.2.1] at e1
    refine ⟨c / yc n s, ?_⟩
    have : v = (((yc n s : ℝ) : ℂ) ^ 2)⁻¹ • (((yc n s : ℝ) : ℂ) ^ 2 • v) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hy), one_smul]
    rw [this, ← e1, smul_smul, smul_smul]; congr 1; field_simp
  intro s
  induction s with
  | zero =>
    intro hs
    have h0 : ∀ v, St S P Q R D (-((2 * (0 : ℕ) + 3) / 4)) v → ∃ c : ℂ, v = c • o 0 := fun v hv =>
      huniq v (by convert hv using 1; push_cast; ring)
    exact ⟨h0, step 0 hs h0⟩
  | succ s ih =>
    intro hs
    have he := (ih (by omega)).2
    have h0 : ∀ v, St S P Q R D (-((2 * (s + 1 : ℕ) + 3) / 4)) v → ∃ c : ℂ, v = c • o (s + 1) := by
      intro v hv
      obtain ⟨c, hc⟩ := he (X *ᵥ v) (by convert h.X_st hv using 1; push_cast; ring)
      have hy : ((xc n s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (xc_pos hs).ne'
      have e1 : X *ᵥ (X *ᵥ v) = ((xc n s : ℝ) : ℂ) ^ 2 • v := by
        rw [h.X_sq hv]; congr 1
        have := congrArg (fun x : ℝ => (x : ℂ)) (xc_sq hs)
        push_cast at this ⊢; rw [this]; ring
      rw [hc, mulVec_smul, (o_all h hw hw0 hs).1] at e1
      refine ⟨c / xc n s, ?_⟩
      have : v = (((xc n s : ℝ) : ℂ) ^ 2)⁻¹ • (((xc n s : ℝ) : ℂ) ^ 2 • v) := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hy), one_smul]
      rw [this, ← e1, smul_smul, smul_smul]; congr 1; field_simp
    exact ⟨h0, step (s + 1) hs h0⟩

/-- the path spans the vectors of total spin zero -/
theorem path_span {v : ι → ℂ} (hv : ∀ a, (S a + P a + Q a + R a + D a) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (Set.range (Sum.elim (fun j : Fin n => o j) (fun i : Fin n => e i))) := by
  set Sp := Submodule.span ℂ (Set.range (Sum.elim (fun j : Fin n => o j) (fun i : Fin n => e i))) with hSp
  set t := dot S P + dot S Q with ht
  have tH : tᴴ = t := by
    have k : ∀ (A : Fin 3 → Matrix ι ι ℂ), (∀ a, (A a)ᴴ = A a) → (∀ i j, A i * S j = S j * A i) → (dot S A)ᴴ = dot S A := by
      intro A hA hc
      simp only [dot, conjTranspose_add, conjTranspose_mul, h.sS, hA, hc]
    rw [ht, conjTranspose_add, k P h.sP h.PS, k Q h.sQ h.QS]
  let W : Submodule ℂ (EuclideanSpace ℂ ι) :=
    { carrier := {x | ∀ a, (S a + P a + Q a + R a + D a) *ᵥ x.ofLp = 0}
      add_mem' := fun {x y} hx hy a => by
        change _ *ᵥ (x.ofLp + y.ofLp) = 0; rw [mulVec_add, hx a, hy a, add_zero]
      zero_mem' := fun a => by change _ *ᵥ (0 : ι → ℂ) = 0; rw [mulVec_zero]
      smul_mem' := fun c x hx a => by change _ *ᵥ (c • x.ofLp) = 0; rw [mulVec_smul, hx a, smul_zero] }
  have hT0 := isSymmetric_toEuclideanLin_iff.mpr (show t.IsHermitian from tH)
  have hinv : ∀ x ∈ W, t.toEuclideanLin x ∈ W := fun x hx a => by
    change _ *ᵥ (t *ᵥ x.ofLp) = 0
    rw [mulVec_mulVec, ((h.tot_SP a).add_right (h.tot_SQ a)).eq, ← mulVec_mulVec, hx a, mulVec_zero]
  have hT := hT0.restrict_invariant hinv
  have htop := Submodule.orthogonal_eq_bot_iff.1 hT.orthogonalComplement_iSup_eigenspaces_eq_bot
  have key : ∀ x : W, (x : EuclideanSpace ℂ ι).ofLp ∈ Sp := by
    intro x
    have hx : x ∈ ⨆ μ, Module.End.eigenspace (t.toEuclideanLin.restrict hinv) μ := by rw [htop]; trivial
    refine Submodule.iSup_induction _ (motive := fun y : W => (y : EuclideanSpace ℂ ι).ofLp ∈ Sp) hx ?_ Sp.zero_mem
      (fun y z hy hz => Sp.add_mem hy hz)
    intro μ y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact Sp.zero_mem
    have hre : ((μ.re : ℝ) : ℂ) = μ := by
      have := hT.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector ⟨hy, hy0⟩)
      exact Complex.conj_eq_iff_re.1 this
    have hyv : (y : EuclideanSpace ℂ ι).ofLp ≠ 0 := fun h0 => hy0 (by
      apply Subtype.ext; ext i; exact congrFun h0 i)
    have hst : St S P Q R D ((μ.re : ℝ) : ℂ) (y : EuclideanSpace ℂ ι).ofLp := ⟨y.2, by
      rw [hre]
      have := Module.End.mem_eigenspace_iff.1 hy
      exact congrArg (fun z : W => (z : EuclideanSpace ℂ ι).ofLp) this⟩
    rcases mu_all h hyv hst with ⟨j, hj, hm⟩ | ⟨j, hj, hm⟩
    · obtain ⟨c, hc⟩ := (mult_one h hw hw0 huniq j hj).1 _ (by convert hst using 1; rw [hm]; push_cast; ring)
      rw [hc]
      exact Sp.smul_mem c (Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩)
    · obtain ⟨c, hc⟩ := (mult_one h hw hw0 huniq j hj).2 _ (by convert hst using 1; rw [hm]; push_cast; ring)
      rw [hc]
      exact Sp.smul_mem c (Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩)
  exact key ⟨WithLp.toLp 2 v, hv⟩

/-- every eigenvalue of `4X + 2Y` on the vectors of total spin zero is an eigenvalue of the matrix `M` -/
theorem transfer_back {l : ℝ} {v : ι → ℂ} (hv0 : v ≠ 0) (hv : ∀ a, (S a + P a + Q a + R a + D a) *ᵥ v = 0)
    (hQ : ((4 : ℂ) • X + (2 : ℂ) • Y) *ᵥ v = (l : ℂ) • v) : ∃ u : Fin n ⊕ Fin n → ℝ, u ≠ 0 ∧ M n *ᵥ u = l • u := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (path_span h hw hw0 huniq hv)
  rw [Fintype.sum_sum_type] at hu
  simp only [Sum.elim_inl, Sum.elim_inr] at hu
  have ind := Fintype.linearIndependent_iff.1 (path_indep h hw hw0)
    (Sum.elim (fun j : Fin n => ∑ i, ((B n i j : ℝ) : ℂ) * u (Sum.inr i) - l * u (Sum.inl j))
      (fun i : Fin n => ∑ j, ((B n i j : ℝ) : ℂ) * u (Sum.inl j) - l * u (Sum.inr i))) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sub_smul, sum_sub_distrib, sum_smul]
    have : ((4 : ℂ) • X + (2 : ℂ) • Y) *ᵥ v = ∑ j : Fin n, ∑ i, (((B n i j : ℝ) : ℂ) * u (Sum.inr i)) • o j
        + ∑ i : Fin n, ∑ j, (((B n i j : ℝ) : ℂ) * u (Sum.inl j)) • e i := by
      rw [← hu, mulVec_add, mulVec_sum, mulVec_sum]
      simp only [mulVec_smul, Q_o h hw hw0, Q_e h hw hw0, smul_sum, smul_smul]
      rw [sum_comm, sum_comm (f := fun i j => (u (Sum.inr i) * ((B n i j : ℝ) : ℂ)) • o j), add_comm]
      simp only [mul_comm (u _) (B n _ _ : ℂ)]
    rw [hQ, ← hu, smul_add, smul_sum, smul_sum] at this
    simp only [smul_smul] at this
    rw [← sub_eq_zero] at this
    rw [← neg_eq_zero, ← this]; abel)
  have e1 : ∀ j, ∑ i, ((B n i j : ℝ) : ℂ) * u (Sum.inr i) = l * u (Sum.inl j) := fun j => sub_eq_zero.1 (ind (Sum.inl j))
  have e2 : ∀ i, ∑ j, ((B n i j : ℝ) : ℂ) * u (Sum.inl j) = l * u (Sum.inr i) := fun i => sub_eq_zero.1 (ind (Sum.inr i))
  have hu0 : u ≠ 0 := fun h0 => hv0 (by rw [← hu, h0]; simp)
  have part : ∀ φ : ℂ →ₗ[ℝ] ℝ, M n *ᵥ (fun k => φ (u k)) = l • fun k => φ (u k) := by
    intro φ
    have m : ∀ (r : ℝ) (z : ℂ), φ ((r : ℂ) * z) = r * φ z := fun r z => by
      rw [show (r : ℂ) * z = r • z from (Complex.real_smul).symm, map_smul, smul_eq_mul]
    ext k
    rw [M, fromBlocks_mulVec]
    rcases k with j | i
    · have := congrArg φ (e1 j)
      rw [map_sum, m] at this
      simp only [m] at this
      simpa [mulVec, dotProduct] using this
    · have := congrArg φ (e2 i)
      rw [map_sum, m] at this
      simp only [m] at this
      simpa [mulVec, dotProduct] using this
  by_cases hr : (fun k => Complex.reLm (u k)) = 0
  · refine ⟨fun k => Complex.imLm (u k), fun hi => hu0 ?_, part _⟩
    funext k
    exact Complex.ext (congrFun hr k) (congrFun hi k)
  · exact ⟨_, hr, part _⟩
end

end QGVol
#print axioms QGVol.transfer_back

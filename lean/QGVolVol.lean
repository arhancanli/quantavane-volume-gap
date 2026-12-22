import QGVolMain
import QGVolGeomB
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The Ashtekar–Lewandowski volume operator and the absence of a gap -/

namespace QGVol
open Complex Matrix Finset
open scoped ComplexOrder

section
variable {N : ℕ} (t : Fin N → Fin 3 → ℝ) (d : Fin N → ℕ)

/-- `J_{IK}² = (J_I + J_K)²` -/
noncomputable def Jsq (I K : Fin N) : Matrix (Idx d) (Idx d) ℂ :=
  dot (fun a => Jop d I a + Jop d K a) (fun a => Jop d I a + Jop d K a)

/-- `Q_BR = Σ_{I<K<L} ε(IKL) [J_{IK}², J_{KL}²]` -/
noncomputable def QBR : Matrix (Idx d) (Idx d) ℂ :=
  ∑ I, ∑ K, ∑ L, if I < K ∧ K < L then ((eps t I K L : ℝ) : ℂ) • (Jsq d I K * Jsq d K L - Jsq d K L * Jsq d I K) else 0

/-- the volume operator `V = |Q_BR|^{1/2}` (units `ℓ_P³ √|Z| = 1`); `i Q_BR` is Hermitian -/
noncomputable def Vol : Matrix (Idx d) (Idx d) ℂ := cfc (fun x : ℝ => √|x|) (I • QBR t d)

theorem Jsq_eq {I K : Fin N} (h : I ≠ K) : ∃ c : ℂ, Jsq d I K = c • 1 + (2 : ℂ) • dot (Jop d I) (Jop d K) := by
  have e : Jsq d I K = dot (Jop d I) (Jop d I) + dot (Jop d K) (Jop d K) + (2 : ℂ) • dot (Jop d I) (Jop d K) := by
    simp only [Jsq, dot, add_mul, mul_add, Jop_comm d h.symm]; module
  exact ⟨_, by rw [e, Jop_cas, Jop_cas, ← add_smul]⟩

theorem dot_symm {I K : Fin N} (h : I ≠ K) : dot (Jop d I) (Jop d K) = dot (Jop d K) (Jop d I) := by
  simp only [dot, Jop_comm d h]

/-- `[J_{IK}², J_{KL}²] = -4i J_I·(J_K×J_L)` -/
theorem comm_Jsq {I K L : Fin N} (h1 : I ≠ K) (h2 : K ≠ L) (h3 : I ≠ L) :
    Jsq d I K * Jsq d K L - Jsq d K L * Jsq d I K = (-4 * Complex.I) • triple (Jop d I) (Jop d K) (Jop d L) := by
  obtain ⟨c, hc⟩ := Jsq_eq d h1
  obtain ⟨c', hc'⟩ := Jsq_eq d h2
  have k := comm_dot (S := Jop d K) (A := Jop d I) (B := Jop d L) (Jop_su2 d K) (Jop_comm d h1) (Jop_comm d h2.symm)
    (Jop_comm d h3.symm)
  have k2 : triple (Jop d K) (Jop d I) (Jop d L) = -triple (Jop d I) (Jop d K) (Jop d L) := by
    rw [triple_cyc (A := Jop d L) (B := Jop d K) (C := Jop d I) (Jop_comm d h2) (Jop_comm d h3),
      triple_cyc (A := Jop d I) (B := Jop d L) (C := Jop d K) (Jop_comm d h3.symm) (Jop_comm d h1.symm),
      triple_swap (A := Jop d I) (B := Jop d K) (C := Jop d L) (Jop_comm d h2.symm)]
  rw [k2] at k
  rw [hc, hc', dot_symm d h1]
  have e : ∀ p q : Matrix (Idx d) (Idx d) ℂ, (c • (1 : Matrix (Idx d) (Idx d) ℂ) + (2 : ℂ) • p) * (c' • (1 : Matrix (Idx d) (Idx d) ℂ) + (2 : ℂ) • q)
      - (c' • (1 : Matrix (Idx d) (Idx d) ℂ) + (2 : ℂ) • q) * (c • (1 : Matrix (Idx d) (Idx d) ℂ) + (2 : ℂ) • p) = (4 : ℂ) • (p * q - q * p) := by
    intro p q
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]; module
  rw [e, k]; module

/-- `Q_BR = -4i Q` -/
theorem QBR_eq : QBR t d = (-4 * I) • Qop t d := by
  unfold QBR Qop
  simp only [smul_sum]
  refine sum_congr rfl fun I _ => sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
  split_ifs with h
  · rw [comm_Jsq d h.1.ne h.2.ne (h.1.trans h.2).ne, smul_comm]
  · rw [smul_zero]

theorem iQBR : I • QBR t d = (4 : ℂ) • Qop t d := by
  rw [QBR_eq, smul_smul]; congr 1; linear_combination (-4) * I_sq

theorem Qop_herm : (Qop t d)ᴴ = Qop t d := by
  unfold Qop
  simp only [conjTranspose_sum]
  refine sum_congr rfl fun I _ => sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
  split_ifs with h
  · rw [conjTranspose_smul, triple_herm (Jop_herm d I) (Jop_herm d K) (Jop_herm d L) (Jop_comm d h.1.ne') (Jop_comm d (h.1.trans h.2).ne')
      (Jop_comm d h.2.ne')]
    congr 1; exact Complex.conj_ofReal _
  · exact conjTranspose_zero

theorem iQBR_herm : (I • QBR t d).IsHermitian := by
  rw [iQBR]
  change ((4 : ℂ) • Qop t d)ᴴ = _
  rw [conjTranspose_smul, Qop_herm]; congr 1; simp
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- the functional calculus acts on an eigenvector by the value of the function -/
theorem cfc_eig {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : ι → ℂ} {m : ℝ} (h : A *ᵥ v = (m : ℂ) • v) :
    cfc f A *ᵥ v = ((f m : ℝ) : ℂ) • v := by
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ A) := fun g => (finite_real_spectrum (A := A)).continuousOn g
  have hsa : IsSelfAdjoint A := hA
  let g : ℝ → ℝ := fun x => (f x - f m) / (x - m)
  have e : f = fun x => g x * (x - m) + f m := by
    funext x
    by_cases hx : x = m
    · subst hx; simp
    · have : x - m ≠ 0 := sub_ne_zero.2 hx
      simp only [g]; field_simp; ring
  have e2 : cfc f A = cfc g A * (A - algebraMap ℝ _ m) + algebraMap ℝ _ (f m) := by
    conv_lhs => rw [e]
    rw [cfc_add (a := A) (fun x => g x * (x - m)) (fun _ => f m) (hc _) (hc _), cfc_mul g (fun x => x - m) A (hc _) (hc _),
      cfc_sub (a := A) (fun x : ℝ => x) (fun _ => m) (hc _) (hc _), cfc_id' ℝ A hsa, cfc_const m A hsa, cfc_const (f m) A hsa]
  have s : ∀ r : ℝ, (algebraMap ℝ (Matrix ι ι ℂ) r) *ᵥ v = (r : ℂ) • v := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    ext i; simp
  rw [e2, add_mulVec, ← mulVec_mulVec, sub_mulVec, s, s, h, sub_self, mulVec_zero, zero_add]
end

section
variable {N : ℕ} (t : Fin N → Fin 3 → ℝ) (d : Fin N → ℕ)

/-- `V` is positive semidefinite and `V⁴ = Q_BR* Q_BR`: these two properties say `V = |Q_BR|^{1/2}` -/
theorem Vol_spec : (Vol t d).PosSemidef ∧ Vol t d ^ 4 = (QBR t d)ᴴ * QBR t d := by
  have hA := iQBR_herm t d
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ (I • QBR t d)) := fun g => (finite_real_spectrum (A := I • QBR t d)).continuousOn g
  constructor
  · open scoped MatrixOrder in
    exact nonneg_iff_posSemidef.1 (cfc_nonneg fun x _ => Real.sqrt_nonneg _)
  · unfold Vol
    have hsa : IsSelfAdjoint (I • QBR t d) := hA
    rw [show cfc (fun x : ℝ => √|x|) (I • QBR t d) ^ 4 = cfc (fun x : ℝ => √|x| ^ 4) (I • QBR t d) from
      (cfc_pow (fun x : ℝ => √|x|) 4 (I • QBR t d) (hc _) hsa).symm]
    have : (fun x : ℝ => √|x| ^ 4) = fun x => x ^ 2 := by
      funext x
      rw [show √|x| ^ 4 = (√|x| ^ 2) ^ 2 by ring, Real.sq_sqrt (abs_nonneg x), sq_abs]
    rw [this, cfc_pow (fun x : ℝ => x) 2 (I • QBR t d) (hc _) hsa, cfc_id' ℝ (I • QBR t d) hsa, sq]
    nth_rewrite 1 [← hA.eq]
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp

/-- an eigenvector of `Q` with eigenvalue `l` is an eigenvector of `V` with eigenvalue `2 √|l|` -/
theorem Vol_eig {v : Idx d → ℂ} {l : ℝ} (h : Qop t d *ᵥ v = (l : ℂ) • v) : Vol t d *ᵥ v = ((2 * √|l| : ℝ) : ℂ) • v := by
  have := cfc_eig (iQBR_herm t d) (fun x => √|x|) (v := v) (m := 4 * l) (by
    rw [iQBR, smul_mulVec, h, smul_smul]; push_cast; rfl)
  unfold Vol
  rw [this]; congr 2
  rw [abs_mul, Real.sqrt_mul (abs_nonneg _), show |(4 : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
end

theorem bound_small {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 2 ≤ n ∧ 2 * √((n : ℝ) * √(2 * n + 1) / 2 ^ n) < δ := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).eventually (gt_mem_nhds (show 0 < δ ^ 2 / 8 by positivity))
  obtain ⟨n, h1, h2⟩ := (h.and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨n, h2, ?_⟩
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have e1 : √(2 * (n : ℝ) + 1) ≤ 2 * n := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have e2 : (n : ℝ) * √(2 * n + 1) / 2 ^ n ≤ 2 * ((n : ℝ) ^ 2 / 2 ^ n) := by
    have e0 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ n by positivity)
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have e3 : √((n : ℝ) * √(2 * n + 1) / 2 ^ n) < δ / 2 := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
  linarith

/-- for signs `σ = ±(4,2,2,0)` the volume operator has arbitrarily small positive eigenvalues on gauge invariant vectors -/
theorem no_gap_of_sig {t : Fin 5 → Fin 3 → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (h1 : sig (eps t) 0 1 2 = 4 * s)
    (h2 : sig (eps t) 0 1 3 = 2 * s) (h3 : sig (eps t) 0 2 3 = 2 * s) (h4 : sig (eps t) 1 2 3 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ x : ℝ, 0 < x ∧ x < δ ∧
      ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Vol t (spins n) *ᵥ v = (x : ℂ) • v := by
  obtain ⟨n, hn, hb⟩ := bound_small hδ
  obtain ⟨l, hl, hl2, u, hu, hM⟩ := M_small n (by omega)
  obtain ⟨v, hv0, hv, hQ⟩ := eig_of_sig h1 h2 h3 h4 (by omega) hu hM
  have hV := Vol_eig _ _ hQ
  have ha : |s * l| = l := by rcases hs with rfl | rfl <;> simp [abs_of_pos hl]
  rw [ha] at hV
  refine ⟨n, hn, 2 * √l, by positivity, ?_, v, hv0, hv, hV⟩
  have := Real.sqrt_le_sqrt hl2
  linarith

/-- **No volume gap** at the vertex with the five tangents of the text -/
theorem volume_no_gap {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 2 ≤ n ∧ ∃ x : ℝ, 0 < x ∧ x < δ ∧
    ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Vol tang (spins n) *ᵥ v = (x : ℂ) • v := by
  obtain ⟨h1, h2, h3, h4⟩ := tang_sig
  exact no_gap_of_sig (Or.inl rfl) (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring) h4 hδ

/-- **No volume gap** at every five-valent vertex with tangents in general position and not in a closed half-space:
the edges can be numbered so that the spins `1/2, (n-1)/2, n/2, n/2, n/2` give arbitrarily small positive volumes -/
theorem volume_no_gap_general (t : Fin 5 → Fin 3 → ℝ)
    (hgp : ∀ I K L : Fin 5, I ≠ K → I ≠ L → K ≠ L → Matrix.det (Matrix.of ![t I, t K, t L]) ≠ 0)
    (hhalf : ∀ f : Fin 3 → ℝ, f ≠ 0 → ∃ I, f 0 * t I 0 + f 1 * t I 1 + f 2 * t I 2 < 0) :
    ∃ p : Equiv.Perm (Fin 5), ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 2 ≤ n ∧ ∃ x : ℝ, 0 < x ∧ x < δ ∧
      ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Vol (fun I => t (p I)) (spins n) *ᵥ v = (x : ℂ) • v := by
  obtain ⟨p, s, hs, h1, h2, h3, h4⟩ := geom t hgp hhalf
  exact ⟨p, fun δ hδ => no_gap_of_sig hs h1 h2 h3 h4 hδ⟩

end QGVol
#print axioms QGVol.Vol_spec
#print axioms QGVol.volume_no_gap
#print axioms QGVol.volume_no_gap_general

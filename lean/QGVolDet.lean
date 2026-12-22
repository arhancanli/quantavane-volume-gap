import QGVolFinal

/-! # `Q` as an operator on the gauge invariant vectors: matrix, determinant, symmetry of the spectrum -/

namespace QGVol
open Complex Matrix Finset

/-- the path `o_1, …, o_n` and `e_1, …, e_n` as vectors of the tensor product -/
noncomputable def path (n : ℕ) : Fin n ⊕ Fin n → Idx (spins n) → ℂ := Sum.elim
  (fun j : Fin n => ov n (triple (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2))
    (triple (Jop (spins n) 0) (fun i => Jop (spins n) 1 i + Jop (spins n) 2 i) (Jop (spins n) 3)) (w0 (spins n) n) j)
  (fun i : Fin n => ev n (triple (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2))
    (triple (Jop (spins n) 0) (fun i => Jop (spins n) 1 i + Jop (spins n) 2 i) (Jop (spins n) 3)) (w0 (spins n) n) i)

section
variable {n : ℕ} (hn : 1 ≤ n)
include hn

theorem path_mem (k : Fin n ⊕ Fin n) : path n k ∈ InvSp (spins n) := by
  rcases k with k | k
  · exact (inv_iff _).2 (o_st (spins_sys hn) (spins_w hn) (spins_w0 hn) k k.2).1.inv
  · exact (inv_iff _).2 (e_all (spins_sys hn) (spins_w hn) (spins_w0 hn) k.2).1.inv

theorem Q_on_inv {v : Idx (spins n) → ℂ} (hv : Inv (spins n) v) : Qop tang (spins n) *ᵥ v
    = ((4 : ℂ) • triple (Jop (spins n) 0) (Jop (spins n) 1) (Jop (spins n) 2)
      + (2 : ℂ) • triple (Jop (spins n) 0) (fun i => Jop (spins n) 1 i + Jop (spins n) 2 i) (Jop (spins n) 3)) *ᵥ v := by
  obtain ⟨h1, h2, h3, h4⟩ := tang_sig
  unfold sig at h1 h2 h3 h4
  rw [Qop, sum_ten (fun I K L => ((eps tang I K L : ℝ) : ℂ) • triple (Jop (spins n) I) (Jop (spins n) K) (Jop (spins n) L)),
    reduce (spins_sys hn) ((inv_iff v).1 hv) (s := 1) (by rw [mul_one]; exact_mod_cast h1) (by rw [mul_one]; exact_mod_cast h2)
      (by rw [mul_one]; exact_mod_cast h3) (by exact_mod_cast h4), one_smul]

/-- on the path `Q` is the matrix `M n` -/
theorem Q_path (k : Fin n ⊕ Fin n) : Qop tang (spins n) *ᵥ path n k = ∑ m, ((M n m k : ℝ) : ℂ) • path n m := by
  rw [Q_on_inv hn (path_mem hn k), Fintype.sum_sum_type]
  rcases k with j | i
  · refine (Q_o (spins_sys hn) (spins_w hn) (spins_w0 hn) j).trans ?_
    simp [M, path]
  · refine (Q_e (spins_sys hn) (spins_w hn) (spins_w0 hn) i).trans ?_
    simp [M, path]

theorem Q_mem (v : Idx (spins n) → ℂ) (hv : v ∈ InvSp (spins n)) : (Qop tang (spins n)).mulVecLin v ∈ InvSp (spins n) := by
  have h := spins_sys hn
  have hv' := (inv_iff v).1 hv
  rw [mulVecLin_apply, Q_on_inv hn hv]
  refine (inv_iff _).2 fun a => ?_
  rw [mulVec_mulVec, (((h.X_tot a).smul_right (4 : ℂ)).add_right ((h.Y_tot a).smul_right (2 : ℂ))).eq, ← mulVec_mulVec, hv', mulVec_zero]

/-- the operator `Q` on the space of gauge invariant vectors -/
noncomputable def Qinv : InvSp (spins n) →ₗ[ℂ] InvSp (spins n) := (Qop tang (spins n)).mulVecLin.restrict (Q_mem hn)

/-- `|det Q| = 4⁻ⁿ n!² (2n+1)!/(n+1)` on the gauge invariant vectors -/
theorem det_Q : ‖LinearMap.det (Qinv hn)‖ = (n.factorial : ℝ) ^ 2 * (2 * n + 1).factorial / ((n + 1) * 4 ^ n) := by
  haveI : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have li : LinearIndependent ℂ (fun k => (⟨path n k, path_mem hn k⟩ : InvSp (spins n))) :=
    LinearIndependent.of_comp (InvSp (spins n)).subtype (path_indep (spins_sys hn) (spins_w hn) (spins_w0 hn))
  let b := basisOfLinearIndependentOfCardEqFinrank li (by rw [inv_finrank hn]; simp [two_mul])
  have hb : ∀ k, b k = ⟨path n k, path_mem hn k⟩ := fun k => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hm : LinearMap.toMatrix b b (Qinv hn) = Complex.ofRealHom.mapMatrix (M n) := by
    ext m k
    have e : Qinv hn (b k) = ∑ m, ((M n m k : ℝ) : ℂ) • b m := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [hb]
      exact Q_path hn k
    rw [LinearMap.toMatrix_apply, e, b.repr_sum_self]
    rfl
  rw [← LinearMap.det_toMatrix b, hm, ← RingHom.map_det]
  change ‖((M n).det : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, det_M, det_B_sq]

omit hn in
/-- the spectrum of `M` is symmetric -/
theorem M_symm {l : ℝ} {u : Fin n ⊕ Fin n → ℝ} (hu : u ≠ 0) (h : M n *ᵥ u = l • u) : ∃ u' : Fin n ⊕ Fin n → ℝ, u' ≠ 0 ∧ M n *ᵥ u' = (-l) • u' := by
  refine ⟨Sum.elim (u ∘ Sum.inl) (-(u ∘ Sum.inr)), fun h0 => hu ?_, ?_⟩
  · funext k
    rcases k with k | k
    · exact congrFun h0 (Sum.inl k)
    · have := congrFun h0 (Sum.inr k); simpa using this
  · rw [M, fromBlocks_mulVec] at h ⊢
    ext k
    have := congrFun h k
    rcases k with k | k
    · simp [mulVec_neg] at this ⊢; linarith
    · simp [mulVec_neg] at this ⊢; linarith

/-- with `l` also `-l` is an eigenvalue of `Q` on the gauge invariant vectors -/
theorem Q_symm {l : ℝ} (h : ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop tang (spins n) *ᵥ v = (l : ℂ) • v) :
    ∃ v : Idx (spins n) → ℂ, v ≠ 0 ∧ Inv (spins n) v ∧ Qop tang (spins n) *ᵥ v = ((-l : ℝ) : ℂ) • v := by
  obtain ⟨u, hu, hM⟩ := (tang_iff hn l).1 h
  exact (tang_iff hn (-l)).2 (M_symm hu hM)
end

end QGVol
#print axioms QGVol.det_Q
#print axioms QGVol.Q_symm

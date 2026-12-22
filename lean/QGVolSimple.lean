import QGVolDet

/-! # Every eigenvalue of `Q` on the gauge invariant vectors is simple -/

namespace QGVol
open Complex Matrix Finset

/-- an eigenvector of the tridiagonal matrix whose first coordinate vanishes is zero -/
theorem M_first {n : ℕ} (hn : 1 ≤ n) {l : ℂ} {u : Fin n ⊕ Fin n → ℂ} (h : Complex.ofRealHom.mapMatrix (M n) *ᵥ u = l • u)
    (h0 : u (Sum.inl ⟨0, hn⟩) = 0) : u = 0 := by
  have e1 : ∀ i : Fin n, ∑ j, ((B n i j : ℝ) : ℂ) * u (Sum.inl j) = l * u (Sum.inr i) := by
    intro i; have := congrFun h (Sum.inr i)
    simpa [mulVec, dotProduct, M, Fintype.sum_sum_type] using this
  have e2 : ∀ j : Fin n, ∑ i, ((B n i j : ℝ) : ℂ) * u (Sum.inr i) = l * u (Sum.inl j) := by
    intro j; have := congrFun h (Sum.inl j)
    simpa [mulVec, dotProduct, M, Fintype.sum_sum_type] using this
  have key : ∀ k (hk : k < n), u (Sum.inl ⟨k, hk⟩) = 0 ∧ u (Sum.inr ⟨k, hk⟩) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hx : u (Sum.inl ⟨k, hk⟩) = 0 := by
        rcases k with _ | m
        · exact h0
        · have hm : m < n := by omega
          have h1 := e1 ⟨m, hm⟩
          rw [(ih m (by omega) hm).2, mul_zero, sum_eq_single ⟨m + 1, hk⟩] at h1
          · refine (mul_eq_zero.1 h1).resolve_left ?_
            have hB : B n ⟨m, hm⟩ ⟨m + 1, hk⟩ = 4 * xc n m := by
              unfold B xc
              rw [if_neg (show ¬ (m + 1 = m) by omega), if_pos rfl]; ring
            rw [hB]; exact_mod_cast (mul_pos four_pos (xc_pos hk)).ne'
          · intro j _ hj
            by_cases h2 : (j : ℕ) = m
            · rw [show j = ⟨m, hm⟩ from Fin.ext h2, (ih m (by omega) hm).1, mul_zero]
            · unfold B
              rw [if_neg h2, if_neg (fun h3 => hj (Fin.ext h3)), ofReal_zero, zero_mul]
          · simp
      refine ⟨hx, ?_⟩
      have h1 := e2 ⟨k, hk⟩
      rw [hx, mul_zero, sum_eq_single ⟨k, hk⟩] at h1
      · refine (mul_eq_zero.1 h1).resolve_left ?_
        have hB : B n ⟨k, hk⟩ ⟨k, hk⟩ = 2 * yc n k := by
          unfold B yc
          rw [if_pos rfl]; ring
        rw [hB]; exact_mod_cast (mul_pos two_pos (yc_pos hk)).ne'
      · intro i _ hi
        by_cases h2 : k = (i : ℕ) + 1
        · rw [show u (Sum.inr i) = 0 from (ih i (by omega) i.2).2, mul_zero]
        · unfold B
          rw [if_neg (show ¬ ((⟨k, hk⟩ : Fin n) : ℕ) = i from fun h3 => hi (Fin.ext h3.symm)), if_neg h2, ofReal_zero, zero_mul]
      · simp
  funext k
  rcases k with k | k
  · exact (key k k.2).1
  · exact (key k k.2).2

/-- **Simplicity**: two gauge invariant eigenvectors of `Q` with the same eigenvalue are proportional -/
theorem Q_simple {n : ℕ} (hn : 1 ≤ n) {l : ℂ} {v v' : Idx (spins n) → ℂ} (hv0 : v ≠ 0) (hv : Inv (spins n) v)
    (hv' : Inv (spins n) v') (hQ : Qop tang (spins n) *ᵥ v = l • v) (hQ' : Qop tang (spins n) *ᵥ v' = l • v') :
    ∃ c : ℂ, v' = c • v := by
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
  have zero : ∀ z : InvSp (spins n), Qinv hn z = l • z → b.repr z (Sum.inl ⟨0, hn⟩) = 0 → z = 0 := by
    intro z hz h0
    have h1 := LinearMap.toMatrix_mulVec_repr b b (Qinv hn) z
    rw [hm, hz, map_smul] at h1
    have h2 := M_first hn (u := b.repr z) h1 h0
    exact b.repr.map_eq_zero_iff.1 (DFunLike.coe_injective h2)
  let z : InvSp (spins n) := ⟨v, hv⟩
  let z' : InvSp (spins n) := ⟨v', hv'⟩
  have hz : Qinv hn z = l • z := Subtype.ext hQ
  have hz' : Qinv hn z' = l • z' := Subtype.ext hQ'
  have hne : b.repr z (Sum.inl ⟨0, hn⟩) ≠ 0 := fun h0 => hv0 (congrArg Subtype.val (zero z hz h0))
  set c := b.repr z' (Sum.inl ⟨0, hn⟩) / b.repr z (Sum.inl ⟨0, hn⟩) with hc
  have := zero (z' - c • z) (by rw [map_sub, map_smul, hz, hz', smul_sub, smul_comm]) (by
    rw [map_sub, map_smul]
    change b.repr z' _ - c * b.repr z _ = 0
    rw [hc, div_mul_cancel₀ _ hne, sub_self])
  exact ⟨c, congrArg Subtype.val (sub_eq_zero.1 this)⟩

end QGVol
#print axioms QGVol.Q_simple

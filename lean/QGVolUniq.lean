import QGVolStart
import QGVolAll

/-! # The vector `o_1` is unique up to a factor -/

namespace QGVol
open Complex Matrix Finset
open scoped ComplexOrder

macro "pos_tac" : tactic => `(tactic| (first | positivity | (ring_nf; positivity) | nlinarith))

section
variable {N : ℕ} {d : Fin N → ℕ}

/-- a vector as a function of all integer labels, zero outside the range -/
noncomputable def ext (v : Idx d → ℂ) (y : Fin N → ℕ) : ℂ :=
  if h : ∀ I, y I ≤ d I then v fun I => ⟨y I, Nat.lt_succ_of_le (h I)⟩ else 0

/-- the integer labels of a basis vector -/
def lab (x : Idx d) : Fin N → ℕ := fun I => x I

theorem ext_lab (v : Idx d → ℂ) (x : Idx d) : ext v (lab x) = v x := by
  have : ∀ I, lab x I ≤ d I := fun I => Nat.lt_succ_iff.1 (x I).2
  rw [ext, dif_pos this]; rfl

theorem ext_update (v : Idx d → ℂ) (x : Idx d) (K : Fin N) (k : Fin (d K + 1)) :
    v (Function.update x K k) = ext v (Function.update (lab x) K k) := by
  rw [← ext_lab v (Function.update x K k)]; congr 1; funext I
  by_cases h : I = K
  · subst h; simp [lab]
  · simp [lab, h]

theorem dn_sum {m : ℕ} (i : Fin (m + 1)) (g : ℕ → ℂ) :
    ∑ k : Fin (m + 1), (up m)ᴴ i k * g k
      = if 0 < (i : ℕ) then ((√((i : ℕ) * (m + 1 - (i : ℕ))) : ℝ) : ℂ) * g (i - 1) else 0 := by
  simp only [conjTranspose_apply, up]
  split_ifs with h0
  · have hi := i.2
    have h2 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℕ) - 1 := by rw [Nat.cast_sub h0]; simp
    rw [sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 1))]
    · rw [if_pos (show (i : ℕ) = (i : ℕ) - 1 + 1 by omega)]
      change starRingEnd ℂ _ * _ = _
      rw [Complex.conj_ofReal]
      simp only [h2]
      rw [show ((i : ℕ) : ℝ) - 1 + 1 = (i : ℕ) by ring, show (m : ℝ) - ((i : ℕ) - 1) = m + 1 - (i : ℕ) by ring]
    · intro l _ hl
      rw [if_neg (fun h' => hl (Fin.ext (by simp only []; omega))), star_zero, zero_mul]
    · simp
  · refine sum_eq_zero fun l _ => ?_
    rw [if_neg (by omega), star_zero, zero_mul]

theorem act_dn (K : Fin N) (v : Idx d → ℂ) (x : Idx d) :
    (act d K ((up (d K))ᴴ) *ᵥ v) x = if 0 < lab x K then ((√((lab x K : ℕ) * (d K + 1 - (lab x K : ℕ))) : ℝ) : ℂ)
      * ext v (Function.update (lab x) K (lab x K - 1)) else 0 := by
  rw [act_mulVec]; simp only [ext_update]; exact dn_sum (x K) (fun k => ext v (Function.update (lab x) K k))

theorem Jop_dn (K : Fin N) : Jop d K 0 - I • Jop d K 1 = act d K ((up (d K))ᴴ) := by
  have : (up (d K))ᴴ = spinM (d K) 0 - I • spinM (d K) 1 := by
    change (up (d K))ᴴ = (1 / 2 : ℂ) • (up (d K) + (up (d K))ᴴ) - I • ((-I / 2) • (up (d K) - (up (d K))ᴴ))
    rw [smul_smul, show I * (-I / 2) = 1 / 2 by linear_combination (-1 / 2) * I_sq]; module
  have h := congrArg (actHom d K) this
  rw [map_sub, map_smul] at h
  exact h.symm
end

section
variable {d : Fin 5 → ℕ} {n : ℕ} (h0 : d 0 = 1) (h1 : d 1 + 1 = n) (h2 : d 2 = n) (h3 : d 3 = n) (h4 : d 4 = n)

/-- the vector is a pair of vectors of spin zero -/
def Two (d : Fin 5 → ℕ) (v : Idx d → ℂ) : Prop :=
  (∀ a, (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) *ᵥ v = 0) ∧ ∀ a, (Jop d 3 a + Jop d 4 a) *ᵥ v = 0

include h0 h1 h2 h3 h4 in
theorem two_of_St {v : Idx d → ℂ} (hv : St (Jop d 0) (Jop d 1) (Jop d 2) (Jop d 3) (Jop d 4) (-(3 / 4)) v) : Two d v := by
  have hs := sys (d := d) (n := n) h0 h1 h2 h3 h4
  have hK := hs.K_sq hv
  rw [show ((2 * (-(3 / 4) + 1 / 2)) ^ 2 - 1 / 4 : ℂ) = 0 by norm_num, zero_smul] at hK
  have k := dot_zero (fun a => by rw [conjTranspose_add, conjTranspose_add, Jop_herm, Jop_herm, Jop_herm]) hK
  refine ⟨k, fun a => ?_⟩
  have := hv.inv a
  rw [show Jop d 0 a + Jop d 1 a + Jop d 2 a + Jop d 3 a + Jop d 4 a
      = (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) + (Jop d 3 a + Jop d 4 a) by abel, add_mulVec, k a, zero_add] at this
  exact this

theorem comb0 {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℂ} {v : ι → ℂ} (hA : A *ᵥ v = 0) (hC : C *ᵥ v = 0) (c : ℂ) :
    (A + c • C) *ᵥ v = 0 := by rw [add_mulVec, smul_mulVec, hA, hC, smul_zero, add_zero]

theorem rsqrt_ne {a : ℝ} (h : 0 < a) : ((√a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h).ne'

theorem upd0 (a b c p q z : ℕ) : Function.update ![a, b, c, p, q] 0 z = ![z, b, c, p, q] := by
  funext J; fin_cases J <;> rfl
theorem upd1 (a b c p q z : ℕ) : Function.update ![a, b, c, p, q] 1 z = ![a, z, c, p, q] := by
  funext J; fin_cases J <;> rfl
theorem upd2 (a b c p q z : ℕ) : Function.update ![a, b, c, p, q] 2 z = ![a, b, z, p, q] := by
  funext J; fin_cases J <;> rfl
theorem upd3 (a b c p q z : ℕ) : Function.update ![a, b, c, p, q] 3 z = ![a, b, c, z, q] := by
  funext J; fin_cases J <;> rfl
theorem upd4 (a b c p q z : ℕ) : Function.update ![a, b, c, p, q] 4 z = ![a, b, c, p, z] := by
  funext J; fin_cases J <;> rfl

include h0 h1 h2 h3 h4 in
theorem rng {a b c p q : ℕ} (ha : a ≤ 1) (hb : b + 1 ≤ n) (hc : c ≤ n) (hp : p ≤ n) (hq : q ≤ n) :
    ∃ x : Idx d, lab x = ![a, b, c, p, q] := by
  refine ⟨fun J => ⟨![a, b, c, p, q] J, ?_⟩, rfl⟩
  fin_cases J
  · change a < d 0 + 1; omega
  · change b < d 1 + 1; omega
  · change c < d 2 + 1; omega
  · change p < d 3 + 1; omega
  · change q < d 4 + 1; omega

include h0 h1 h2 h3 h4 in
/-- lowering relation for the first three edges -/
theorem F_left {v : Idx d → ℂ} (hv : Two d v) {a b c p q : ℕ} (ha : a ≤ 1) (hb : b + 1 ≤ n) (hc : c ≤ n) (hp : p ≤ n) (hq : q ≤ n) :
    (if 0 < a then ((√((a : ℝ) * ((d 0 : ℝ) + 1 - a)) : ℝ) : ℂ) * ext v ![a - 1, b, c, p, q] else 0)
      + ((if 0 < b then ((√((b : ℝ) * ((d 1 : ℝ) + 1 - b)) : ℝ) : ℂ) * ext v ![a, b - 1, c, p, q] else 0)
        + (if 0 < c then ((√((c : ℝ) * ((d 2 : ℝ) + 1 - c)) : ℝ) : ℂ) * ext v ![a, b, c - 1, p, q] else 0)) = 0 := by
  obtain ⟨x, hx⟩ := rng h0 h1 h2 h3 h4 ha hb hc hp hq
  have e : Jop d 0 0 + (Jop d 1 0 + Jop d 2 0) + (-I) • (Jop d 0 1 + (Jop d 1 1 + Jop d 2 1))
      = act d 0 ((up (d 0))ᴴ) + (act d 1 ((up (d 1))ᴴ) + act d 2 ((up (d 2))ᴴ)) := by
    rw [← Jop_dn, ← Jop_dn, ← Jop_dn]; module
  have := congrFun (comb0 (hv.1 0) (hv.1 1) (-I)) x
  rw [e, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, act_dn, act_dn, act_dn, hx, upd0, upd1, upd2] at this
  exact this

include h0 h1 h2 h3 h4 in
/-- lowering relation for the last two edges -/
theorem F_right {v : Idx d → ℂ} (hv : Two d v) {a b c p q : ℕ} (ha : a ≤ 1) (hb : b + 1 ≤ n) (hc : c ≤ n) (hp : p ≤ n) (hq : q ≤ n) :
    (if 0 < p then ((√((p : ℝ) * ((d 3 : ℝ) + 1 - p)) : ℝ) : ℂ) * ext v ![a, b, c, p - 1, q] else 0)
      + (if 0 < q then ((√((q : ℝ) * ((d 4 : ℝ) + 1 - q)) : ℝ) : ℂ) * ext v ![a, b, c, p, q - 1] else 0) = 0 := by
  obtain ⟨x, hx⟩ := rng h0 h1 h2 h3 h4 ha hb hc hp hq
  have e : Jop d 3 0 + Jop d 4 0 + (-I) • (Jop d 3 1 + Jop d 4 1) = act d 3 ((up (d 3))ᴴ) + act d 4 ((up (d 4))ᴴ) := by
    rw [← Jop_dn, ← Jop_dn]; module
  have := congrFun (comb0 (hv.2 0) (hv.2 1) (-I)) x
  rw [e, add_mulVec, Pi.add_apply, act_dn, act_dn, hx, upd3, upd4] at this
  exact this

include h0 h1 h2 h3 h4 in
/-- a pair of vectors of spin zero with one coefficient zero vanishes -/
theorem two_zero {v : Idx d → ℂ} (hv : Two d v) (hzz : ext v ![0, 0, n, 0, n] = 0) : v = 0 := by
  have hd0 : ((d 0 : ℕ) : ℝ) = 1 := by rw [h0]; simp
  have hd1 : ((d 1 : ℕ) : ℝ) = n - 1 := by rw [← h1]; push_cast; ring
  have hn1 : 1 ≤ n := by omega
  have r0 : ∀ k l, k + l = n → ext v ![0, 0, n, k, l] = 0 := by
    intro k
    induction k with
    | zero => intro l hl; rw [show l = n by omega]; exact hzz
    | succ k ih =>
      intro l hl
      have r := F_right h0 h1 h2 h3 h4 hv (a := 0) (b := 0) (c := n) (p := k + 1) (q := l + 1) (by omega) (by omega) le_rfl
        (by omega) (by omega)
      rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, ih (l + 1) (by omega), mul_zero, zero_add] at r
      refine (mul_eq_zero.1 r).resolve_left (rsqrt_ne ?_)
      rw [h4, ← hl]; push_cast; pos_tac
  have left : ∀ p q, p ≤ n → q ≤ n → ext v ![0, 0, n, p, q] = 0 → ∀ a b c, a ≤ 1 → b + 1 ≤ n → a + b + c = n → ext v ![a, b, c, p, q] = 0 := by
    intro p q hp hq hs
    have c0 : ∀ k m, k + m + 1 = n → ext v ![0, k, m + 1, p, q] = 0 := by
      intro k
      induction k with
      | zero => intro m hm; rw [show m + 1 = n by omega]; exact hs
      | succ k ih =>
        intro m hm
        have r := F_left h0 h1 h2 h3 h4 hv (a := 0) (b := k + 1) (c := m + 1 + 1) (by omega) (by omega) (by omega) hp hq
        rw [if_neg (lt_irrefl 0), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, ih (m + 1) (by omega),
          mul_zero, zero_add, zero_add] at r
        refine (mul_eq_zero.1 r).resolve_left (rsqrt_ne ?_)
        rw [h2, ← hm]; push_cast; pos_tac
    have c1 : ∀ k m, k + m + 1 = n → ext v ![1, k, m, p, q] = 0 := by
      intro k
      induction k with
      | zero =>
        intro m hm
        have r := F_left h0 h1 h2 h3 h4 hv (a := 1) (b := 0) (c := m + 1) (by omega) (by omega) (by omega) hp hq
        rw [if_pos (by omega), if_neg (lt_irrefl 0), if_pos (by omega), Nat.add_sub_cancel, show 1 - 1 = 0 from rfl, c0 0 m hm,
          mul_zero, zero_add, zero_add] at r
        refine (mul_eq_zero.1 r).resolve_left (rsqrt_ne ?_)
        rw [h2, ← hm]; push_cast; pos_tac
      | succ k ih =>
        intro m hm
        have r := F_left h0 h1 h2 h3 h4 hv (a := 1) (b := k + 1) (c := m + 1) (by omega) (by omega) (by omega) hp hq
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, show 1 - 1 = 0 from rfl,
          c0 (k + 1) m hm, ih (m + 1) (by omega), mul_zero, mul_zero, zero_add, zero_add] at r
        refine (mul_eq_zero.1 r).resolve_left (rsqrt_ne ?_)
        rw [h2, ← hm]; push_cast; pos_tac
    intro a b c ha hb hs
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
      exact c0 b m (by omega)
    · exact c1 b c (by omega)
  funext x
  have hlab : lab x = ![lab x 0, lab x 1, lab x 2, lab x 3, lab x 4] := by funext J; fin_cases J <;> rfl
  have b0 : lab x 0 ≤ 1 := by have := (x 0).2; change (x 0 : ℕ) ≤ 1; omega
  have b1 : lab x 1 + 1 ≤ n := by have := (x 1).2; change (x 1 : ℕ) + 1 ≤ n; omega
  have b3 : lab x 3 ≤ n := by have := (x 3).2; change (x 3 : ℕ) ≤ n; omega
  have b4 : lab x 4 ≤ n := by have := (x 4).2; change (x 4 : ℕ) ≤ n; omega
  have hc0 : ((d 0 : ℕ) : ℂ) = 1 := by rw [h0]; simp
  have hc2 : ((d 2 : ℕ) : ℂ) = n := by rw [h2]
  have hc3 : ((d 3 : ℕ) : ℂ) = n := by rw [h3]
  have hc4 : ((d 4 : ℕ) : ℂ) = n := by rw [h4]
  by_cases hs : lab x 0 + lab x 1 + lab x 2 = n
  · by_cases ht : lab x 3 + lab x 4 = n
    · rw [← ext_lab v x, hlab]
      exact left _ _ b3 b4 (r0 _ _ ht) _ _ _ b0 b1 hs
    · have : ((act d 3 (hz (d 3)) + act d 4 (hz (d 4))) *ᵥ v) x = 0 := congrFun (hv.2 2) x
      rw [add_mulVec, Pi.add_apply, act_hz, act_hz, ← add_mul] at this
      refine (mul_eq_zero.1 this).resolve_left fun h5 => ht ?_
      have h6 : ((lab x 3 + lab x 4 : ℕ) : ℂ) = n := by
        push_cast; simp only [lab]; linear_combination -h5 + (1 / 2) * hc3 + (1 / 2) * hc4
      exact_mod_cast h6
  · have : ((act d 0 (hz (d 0)) + (act d 1 (hz (d 1)) + act d 2 (hz (d 2)))) *ᵥ v) x = 0 := congrFun (hv.1 2) x
    rw [add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, act_hz, act_hz, act_hz, ← add_mul, ← add_mul] at this
    refine (mul_eq_zero.1 this).resolve_left fun h5 => hs ?_
    have e1 : ((d 1 : ℕ) : ℂ) + 1 = n := by exact_mod_cast h1
    have h6 : ((lab x 0 + lab x 1 + lab x 2 : ℕ) : ℂ) = n := by
      push_cast; simp only [lab]; linear_combination -h5 + (1 / 2) * hc0 + (1 / 2) * e1 + (1 / 2) * hc2
    exact_mod_cast h6

theorem ext_sub (v w : Idx d → ℂ) (c : ℂ) (y : Fin 5 → ℕ) : ext (v - c • w) y = ext v y - c * ext w y := by
  unfold ext; split_ifs <;> simp

include h0 h1 h2 h3 h4 in
/-- the first joint eigenspace has dimension one -/
theorem w0_uniq (v : Idx d → ℂ) (hv : St (Jop d 0) (Jop d 1) (Jop d 2) (Jop d 3) (Jop d 4) (-(3 / 4)) v) :
    ∃ c : ℂ, v = c • w0 d n := by
  have t1 := two_of_St h0 h1 h2 h3 h4 hv
  have t2 := two_of_St h0 h1 h2 h3 h4 (w0_st h0 h1 h2 h3 h4)
  have hne : ext (w0 d n) ![0, 0, n, 0, n] ≠ 0 := fun hz => w0_ne h0 h1 h2 h3 h4 (two_zero h0 h1 h2 h3 h4 t2 hz)
  refine ⟨ext v ![0, 0, n, 0, n] / ext (w0 d n) ![0, 0, n, 0, n], sub_eq_zero.1 (two_zero h0 h1 h2 h3 h4 ⟨fun a => ?_, fun a => ?_⟩ ?_)⟩
  · rw [mulVec_sub, mulVec_smul, t1.1, t2.1, smul_zero, sub_zero]
  · rw [mulVec_sub, mulVec_smul, t1.2, t2.2, smul_zero, sub_zero]
  · rw [ext_sub, div_mul_cancel₀ _ hne, sub_self]
end

end QGVol
#print axioms QGVol.w0_uniq

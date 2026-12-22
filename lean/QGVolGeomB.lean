import QGVolGeom
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Every five-valent vertex in general position and not in a closed half-space has the signs `±(4,2,2,0)` -/

namespace QGVol

/-- the integer sign -/
noncomputable def sg (x : ℝ) : ℤ := ((SignType.sign x : SignType) : ℤ)

theorem sg_one {x : ℝ} : sg x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sg, sign_neg h, h.le]
  · simp [sg, h]
  · simp [sg, sign_pos h, h]
theorem sg_neg_one {x : ℝ} : sg x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sg, sign_neg h, h]
  · simp [sg, h]
  · simp [sg, sign_pos h, h.le]
theorem sg_mul (x y : ℝ) : sg (x * y) = sg x * sg y := by simp [sg, sign_mul]
theorem sg_neg (x : ℝ) : sg (-x) = -sg x := by simp [sg, Left.sign_neg]
theorem sg_zero : sg 0 = 0 := by simp [sg]

/-! ## the finite part -/

/-- a sign function supported on the ten increasing triples -/
def tri (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (I K L : Fin 5) : ℤ :=
  match I.val, K.val, L.val with
  | 0, 1, 2 => cond b0 1 (-1)
  | 0, 1, 3 => cond b1 1 (-1)
  | 0, 1, 4 => cond b2 1 (-1)
  | 0, 2, 3 => cond b3 1 (-1)
  | 0, 2, 4 => cond b4 1 (-1)
  | 0, 3, 4 => cond b5 1 (-1)
  | 1, 2, 3 => cond b6 1 (-1)
  | 1, 2, 4 => cond b7 1 (-1)
  | 1, 3, 4 => cond b8 1 (-1)
  | 2, 3, 4 => cond b9 1 (-1)
  | _, _, _ => 0

/-- its alternating extension -/
def alt (f : Fin 5 → Fin 5 → Fin 5 → ℤ) (I K L : Fin 5) : ℤ :=
  f I K L - f I L K + f K L I - f K I L + f L I K - f L K I

/-- both signs occur among the triples with a given pair -/
def condA (c : Fin 5 → Fin 5 → Fin 5 → ℤ) : Prop := ∀ I K, I < K → (∃ L, c I K L = 1) ∧ ∃ L, c I K L = -1

/-- the sign rule of one Grassmann–Plücker relation -/
def gp (c : Fin 5 → Fin 5 → Fin 5 → ℤ) (a p q r s : Fin 5) : Prop :=
  ¬ (c a p q * c a r s = 1 ∧ c a p r * c a q s = -1 ∧ c a p s * c a q r = 1) ∧
  ¬ (c a p q * c a r s = -1 ∧ c a p r * c a q s = 1 ∧ c a p s * c a q r = -1)

def condG (c : Fin 5 → Fin 5 → Fin 5 → ℤ) : Prop :=
  gp c 0 1 2 3 4 ∧ gp c 1 0 2 3 4 ∧ gp c 2 0 1 3 4 ∧ gp c 3 0 1 2 4 ∧ gp c 4 0 1 2 3

instance (c) : Decidable (condA c) := by unfold condA; infer_instance
instance (c a p q r s) : Decidable (gp c a p q r s) := by unfold gp; infer_instance
instance (c) : Decidable (condG c) := by unfold condG; infer_instance

/-- number of edges after `L` in the cyclic order of the dual vectors -/
def wins (c : Fin 5 → Fin 5 → Fin 5 → ℤ) (L : Fin 5) : ℕ :=
  let p (x : ℤ) : ℕ := if x = 1 then 1 else 0
  match L.val with
  | 0 => p (c 2 3 4) + p (-c 1 3 4) + p (c 1 2 4) + p (-c 1 2 3)
  | 1 => p (-c 2 3 4) + p (c 0 3 4) + p (-c 0 2 4) + p (c 0 2 3)
  | 2 => p (c 1 3 4) + p (-c 0 3 4) + p (c 0 1 4) + p (-c 0 1 3)
  | 3 => p (-c 1 2 4) + p (c 0 2 4) + p (-c 0 1 4) + p (c 0 1 2)
  | _ => p (c 1 2 3) + p (-c 0 2 3) + p (c 0 1 3) + p (-c 0 1 2)

def pos (c : Fin 5 → Fin 5 → Fin 5 → ℤ) (k : ℕ) : Fin 5 :=
  if wins c 0 = k then 0 else if wins c 1 = k then 1 else if wins c 2 = k then 2 else if wins c 3 = k then 3 else 4

/-- the numbering of the edges -/
def ord (c : Fin 5 → Fin 5 → Fin 5 → ℤ) (r : Fin 5) : Fin 5 :=
  match r.val with
  | 0 => pos c 2
  | 1 => pos c 3
  | 2 => pos c 1
  | 3 => pos c 4
  | _ => pos c 0

def sigZ (c : Fin 5 → Fin 5 → Fin 5 → ℤ) (I K L : Fin 5) : ℤ := c I K L - c I K 4 + c I L 4 - c K L 4

/-- conclusion for a sign function -/
def good (c : Fin 5 → Fin 5 → Fin 5 → ℤ) : Prop :=
  (∀ i j, ord c i = ord c j → i = j) ∧
  ((sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 0 1 2 = 4 ∧ sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 0 1 3 = 2 ∧
    sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 0 2 3 = 2 ∧ sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 1 2 3 = 0) ∨
   (sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 0 1 2 = -4 ∧ sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 0 1 3 = -2 ∧
    sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 0 2 3 = -2 ∧ sigZ (fun I K L => c (ord c I) (ord c K) (ord c L)) 1 2 3 = 0))

instance (c) : Decidable (good c) := by unfold good; infer_instance

theorem finite_part : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, condG (alt (tri b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) →
    condA (alt (tri b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) → good (alt (tri b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) := by
  decide +kernel

/-! ## from vectors to signs -/

noncomputable def dt {N : ℕ} (t : Fin N → Fin 3 → ℝ) (I K L : Fin N) : ℝ := Matrix.det (Matrix.of ![t I, t K, t L])

theorem dt_eq {N : ℕ} (t : Fin N → Fin 3 → ℝ) (I K L : Fin N) : dt t I K L =
    t I 0 * (t K 1 * t L 2 - t K 2 * t L 1) - t I 1 * (t K 0 * t L 2 - t K 2 * t L 0) + t I 2 * (t K 0 * t L 1 - t K 1 * t L 0) := by
  simp [dt, Matrix.det_fin_three]; ring

theorem sg_alt {f : ℝ} (hf : f ≠ 0) : sg f = cond (decide (0 < f)) 1 (-1) := by
  rcases lt_or_gt_of_ne hf with h | h
  · rw [decide_eq_false (not_lt.2 h.le)]; exact sg_neg_one.2 h
  · rw [decide_eq_true h]; exact sg_one.2 h

/-- **Theorem 2** of the text: the edges can be numbered so that `σ = ±(4,2,2,0)` -/
theorem geom (t : Fin 5 → Fin 3 → ℝ)
    (hgp : ∀ I K L : Fin 5, I ≠ K → I ≠ L → K ≠ L → Matrix.det (Matrix.of ![t I, t K, t L]) ≠ 0)
    (hhalf : ∀ f : Fin 3 → ℝ, f ≠ 0 → ∃ I, f 0 * t I 0 + f 1 * t I 1 + f 2 * t I 2 < 0) :
    ∃ p : Equiv.Perm (Fin 5), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ sig (eps fun I => t (p I)) 0 1 2 = 4 * s ∧
      sig (eps fun I => t (p I)) 0 1 3 = 2 * s ∧ sig (eps fun I => t (p I)) 0 2 3 = 2 * s ∧ sig (eps fun I => t (p I)) 1 2 3 = 0 := by
  let b (I K L : Fin 5) : Bool := decide (0 < dt t I K L)
  set f := tri (b 0 1 2) (b 0 1 3) (b 0 1 4) (b 0 2 3) (b 0 2 4) (b 0 3 4) (b 1 2 3) (b 1 2 4) (b 1 3 4) (b 2 3 4) with hf
  have hfs : ∀ I K L : Fin 5, I < K → K < L → f I K L = sg (dt t I K L) := by
    intro I K L h1 h2
    rw [sg_alt (show dt t I K L ≠ 0 from hgp I K L h1.ne (h1.trans h2).ne h2.ne)]
    fin_cases I <;> fin_cases K <;> first | (exact absurd h1 (by decide)) | skip
    all_goals fin_cases L <;> first | (exact absurd h2 (by decide)) | rfl
  have hf0 : ∀ I K L : Fin 5, ¬ (I < K ∧ K < L) → f I K L = 0 := by
    intro I K L h
    rw [hf]; revert h
    generalize b 0 1 2 = b0, b 0 1 3 = b1, b 0 1 4 = b2, b 0 2 3 = b3, b 0 2 4 = b4, b 0 3 4 = b5, b 1 2 3 = b6, b 1 2 4 = b7,
      b 1 3 4 = b8, b 2 3 4 = b9
    revert I K L
    intro I K L h
    fin_cases I <;> fin_cases K <;> fin_cases L <;> first | rfl | exact absurd (by decide) h
  have hc : ∀ I K L : Fin 5, alt f I K L = sg (dt t I K L) := by
    have s1 : ∀ I K L, sg (dt t K I L) = -sg (dt t I K L) := fun I K L => by
      rw [← sg_neg]; congr 1; rw [dt_eq, dt_eq]; ring
    have s2 : ∀ I K L, sg (dt t I L K) = -sg (dt t I K L) := fun I K L => by
      rw [← sg_neg]; congr 1; rw [dt_eq, dt_eq]; ring
    intro I K L
    unfold alt
    rcases lt_trichotomy I K with h1 | h1 | h1
    · rcases lt_trichotomy K L with h2 | h2 | h2
      · rw [hfs I K L h1 h2, hf0 I L K (by omega), hf0 K L I (by omega), hf0 K I L (by omega), hf0 L I K (by omega), hf0 L K I (by omega)]
        ring
      · subst h2
        rw [show dt t I K K = 0 by rw [dt_eq]; ring, sg_zero]; ring
      · rcases lt_trichotomy I L with h3 | h3 | h3
        · rw [hfs I L K h3 h2, hf0 I K L (by omega), hf0 K L I (by omega), hf0 K I L (by omega), hf0 L I K (by omega), hf0 L K I (by omega), s2 I K L]
          ring
        · subst h3
          rw [show dt t I K I = 0 by rw [dt_eq]; ring, sg_zero]; ring
        · rw [hfs L I K h3 h1, hf0 I K L (by omega), hf0 K L I (by omega), hf0 K I L (by omega), hf0 I L K (by omega), hf0 L K I (by omega), s1 I L K, s2 I K L]
          ring
    · subst h1
      rw [show dt t I I L = 0 by rw [dt_eq]; ring, sg_zero]; ring
    · rcases lt_trichotomy I L with h2 | h2 | h2
      · rw [hfs K I L h1 h2, hf0 I K L (by omega), hf0 K L I (by omega), hf0 I L K (by omega), hf0 L I K (by omega), hf0 L K I (by omega), s1 I K L]
        ring
      · subst h2
        rw [show dt t I K I = 0 by rw [dt_eq]; ring, sg_zero]; ring
      · rcases lt_trichotomy K L with h3 | h3 | h3
        · rw [hfs K L I h3 h2, hf0 I K L (by omega), hf0 K I L (by omega), hf0 I L K (by omega), hf0 L I K (by omega), hf0 L K I (by omega), s2 K I L, s1 I K L]
          ring
        · subst h3
          rw [show dt t I K K = 0 by rw [dt_eq]; ring, sg_zero]; ring
        · rw [hfs L K I h3 h1, hf0 I K L (by omega), hf0 K I L (by omega), hf0 I L K (by omega), hf0 L I K (by omega), hf0 K L I (by omega),
            s1 K L I, s2 K I L, s1 I K L]
          ring
  have hc' : alt f = fun I K L => sg (dt t I K L) := by funext I K L; exact hc I K L
  have gpl : ∀ a p q r s, gp (alt f) a p q r s := by
    intro a p q r s
    have rel : dt t a p q * dt t a r s - dt t a p r * dt t a q s + dt t a p s * dt t a q r = 0 := by
      simp only [dt_eq]; ring
    unfold gp
    simp only [hc, ← sg_mul, sg_one, sg_neg_one]
    constructor
    · rintro ⟨h1, h2, h3⟩; linarith
    · rintro ⟨h1, h2, h3⟩; linarith
  have hA : condA (alt f) := by
    intro I K hIK
    obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Fin 5, I ≠ L₀ ∧ K ≠ L₀ := by
      revert I K; decide
    have h0 := hgp I K L₀ hIK.ne hL₀.1 hL₀.2
    change dt t I K L₀ ≠ 0 at h0
    have e : ∀ L, dt t I K L = (t I 1 * t K 2 - t I 2 * t K 1) * t L 0 + (t I 2 * t K 0 - t I 0 * t K 2) * t L 1
        + (t I 0 * t K 1 - t I 1 * t K 0) * t L 2 := fun L => by rw [dt_eq]; ring
    simp only [hc, sg_one, sg_neg_one]
    constructor
    · obtain ⟨L, hL⟩ := hhalf ![-(t I 1 * t K 2 - t I 2 * t K 1), -(t I 2 * t K 0 - t I 0 * t K 2), -(t I 0 * t K 1 - t I 1 * t K 0)]
        (fun h => h0 (by
          have a0 := congrFun h 0; have a1 := congrFun h 1; have a2 := congrFun h 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at a0 a1 a2
          rw [e]; linear_combination (-t L₀ 0) * a0 - t L₀ 1 * a1 - t L₀ 2 * a2))
      refine ⟨L, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hL
      rw [e]; linarith
    · obtain ⟨L, hL⟩ := hhalf ![t I 1 * t K 2 - t I 2 * t K 1, t I 2 * t K 0 - t I 0 * t K 2, t I 0 * t K 1 - t I 1 * t K 0]
        (fun h => h0 (by
          have a0 := congrFun h 0; have a1 := congrFun h 1; have a2 := congrFun h 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at a0 a1 a2
          rw [e]; linear_combination t L₀ 0 * a0 + t L₀ 1 * a1 + t L₀ 2 * a2))
      refine ⟨L, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hL
      rw [e]; linarith
  obtain ⟨hinj, hs⟩ := finite_part _ _ _ _ _ _ _ _ _ _ ⟨gpl _ _ _ _ _, gpl _ _ _ _ _, gpl _ _ _ _ _, gpl _ _ _ _ _, gpl _ _ _ _ _⟩ hA
  rw [← hf] at hinj hs
  refine ⟨Equiv.ofBijective (ord (alt f)) (Finite.injective_iff_bijective.1 fun i j h => hinj i j h), ?_⟩
  have key : ∀ I K L, sig (eps fun I => t (ord (alt f) I)) I K L
      = ((sigZ (fun I K L => alt f (ord (alt f) I) (ord (alt f) K) (ord (alt f) L)) I K L : ℤ) : ℝ) := by
    have e : ∀ x : ℝ, ((sg x : ℤ) : ℝ) = ((SignType.sign x : SignType) : ℝ) := fun x => by
      rcases lt_trichotomy x 0 with h | h | h
      · rw [sg_neg_one.2 h, sign_neg h]; simp
      · rw [h, sg_zero]; simp
      · rw [sg_one.2 h, sign_pos h]; simp
    intro I K L
    unfold sig sigZ
    push_cast
    simp only [hc, e]; rfl
  simp only [Equiv.ofBijective_apply, key]
  rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨1, Or.inl rfl, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num, by rw [h4]; norm_num⟩
  · exact ⟨-1, Or.inr rfl, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num, by rw [h4]; norm_num⟩

end QGVol
#print axioms QGVol.geom

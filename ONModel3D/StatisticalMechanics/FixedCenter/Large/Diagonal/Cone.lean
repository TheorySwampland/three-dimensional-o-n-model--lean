module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Operator
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Polynomials with nonnegative coefficients in the operators keep nonnegative
and monotone functions. Bounds for repeated radius integrals between two
radii, uniform-phase-diagram/arm/diagonal.md, (3)–(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type}

/-- Nonnegative on the unit box. -/
def IsPos (F : Field V) : Prop := ∀ r, ∀ R ∈ box V, 0 ≤ F r R

/-- Monotone on the unit box. -/
def IsMono (F : Field V) : Prop := ∀ r, ∀ R ∈ box V, ∀ Q ∈ box V, R ≤ Q → F r R ≤ F r Q

variable [DecidableEq V]

omit [DecidableEq V] in
theorem IsPos.add {F G : Field V} (hF : IsPos F) (hG : IsPos G) : IsPos (F + G) :=
  fun r R hR => add_nonneg (hF r R hR) (hG r R hR)

omit [DecidableEq V] in
theorem IsMono.add {F G : Field V} (hF : IsMono F) (hG : IsMono G) : IsMono (F + G) :=
  fun r R hR Q hQ h => add_le_add (hF r R hR Q hQ h) (hG r R hR Q hQ h)

theorem update_box {R : V → ℝ} (hR : R ∈ box V) (x : V) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    update R x s ∈ box V := by
  intro y
  by_cases h : y = x
  · subst h
    rwa [update_self]
  · rw [update_of_ne h]
    exact hR y

theorem IsPos.shrink {F : Field V} (hF : IsPos F) (x : V) : IsPos (shrink x F) := by
  intro r R hR
  rw [shrink_apply]
  exact intervalIntegral.integral_nonneg (hR x).1 fun s hs =>
    mul_nonneg hs.1 (hF r _ (update_box hR x ⟨hs.1, hs.2.trans (hR x).2⟩))

theorem IsMono.shrink {F : Field V} (hF : IsPos F) (hM : IsMono F) (x : V) :
    IsMono (shrink x F) := by
  intro r R hR Q hQ h
  rw [shrink_apply, shrink_apply]
  have h1 : ∫ s in (0 : ℝ)..R x, s * F r (update R x s) ≤
      ∫ s in (0 : ℝ)..R x, s * F r (update Q x s) := by
    refine intervalIntegral.integral_mono_on (hR x).1
      ((continuous_line x (F r) R).intervalIntegrable _ _)
      ((continuous_line x (F r) Q).intervalIntegrable _ _) fun s hs => ?_
    have h1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hR x).2⟩
    exact mul_le_mul_of_nonneg_left (hM r _ (update_box hR x h1) _ (update_box hQ x h1)
      (update_le_update_iff.mpr ⟨le_rfl, fun y _ => h y⟩)) hs.1
  refine h1.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_line x (F r) Q).intervalIntegrable 0 (R x))
    ((continuous_line x (F r) Q).intervalIntegrable (R x) (Q x))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (h x) fun s hs =>
    mul_nonneg ((hR x).1.trans hs.1)
      (hF r _ (update_box hQ x ⟨(hR x).1.trans hs.1, hs.2.trans (hQ x).2⟩)))

/-- The polynomials which keep nonnegative functions. -/
def posCone (V : Type) [DecidableEq V] : Subsemiring (Word V) where
  carrier := {p | ∀ F, IsPos F → IsPos (act p F)}
  mul_mem' {p q} hp hq F hF := by
    rw [map_mul]
    exact hp _ (hq _ hF)
  one_mem' F hF := by
    rw [map_one]
    exact hF
  add_mem' {p q} hp hq F hF := by
    rw [map_add]
    exact (hp F hF).add (hq F hF)
  zero_mem' F _ := by
    rw [map_zero]
    exact fun _ _ _ => le_rfl

/-- The polynomials which keep nonnegative monotone functions. -/
def monoCone (V : Type) [DecidableEq V] : Subsemiring (Word V) where
  carrier := {p | ∀ F, IsPos F → IsMono F → IsPos (act p F) ∧ IsMono (act p F)}
  mul_mem' {p q} hp hq F hF hM := by
    rw [map_mul]
    exact hp _ (hq F hF hM).1 (hq F hF hM).2
  one_mem' F hF hM := by
    rw [map_one]
    exact ⟨hF, hM⟩
  add_mem' {p q} hp hq F hF hM := by
    rw [map_add]
    exact ⟨(hp F hF hM).1.add (hq F hF hM).1, (hp F hF hM).2.add (hq F hF hM).2⟩
  zero_mem' F _ _ := by
    rw [map_zero]
    exact ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl⟩

theorem rad_mem_pos (x : V) : rad x ∈ posCone V := fun F hF => by
  rw [act_rad]
  exact hF.shrink x

theorem rad_mem_mono (x : V) : rad x ∈ monoCone V := fun F hF hM => by
  rw [act_rad]
  exact ⟨hF.shrink x, IsMono.shrink hF hM x⟩

theorem move_mem_pos (x y : V) : move x y ∈ posCone V := fun F hF r R hR => by
  rw [act_move]
  exact add_nonneg (hF r R hR) (hF _ R hR)

theorem move_mem_mono (x y : V) : move x y ∈ monoCone V := fun F hF hM =>
  ⟨move_mem_pos x y F hF, fun r R hR Q hQ h => by
    rw [act_move]
    exact add_le_add (hM r R hR Q hQ h) (hM _ R hR Q hQ h)⟩

theorem act_mono {p : Word V} (hp : p ∈ posCone V) {F G : Field V}
    (h : ∀ r, ∀ R ∈ box V, F r R ≤ G r R) (r : V → ℤ) {R : V → ℝ} (hR : R ∈ box V) :
    act p F r R ≤ act p G r R := by
  have h1 := hp (G - F) (fun r R hR => sub_nonneg.mpr (h r R hR)) r R hR
  rw [map_sub] at h1
  exact sub_nonneg.mp h1

theorem integral_pow_line (a b : ℝ) (n : ℕ) :
    ∫ s in a..b, s * ((s ^ 2 - a ^ 2) / 2) ^ n = ((b ^ 2 - a ^ 2) / 2) ^ (n + 1) / (n + 1) := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => ((t ^ 2 - a ^ 2) / 2) ^ (n + 1) / (n + 1))
      (s * ((s ^ 2 - a ^ 2) / 2) ^ n) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 - a ^ 2) / 2) s s := by
      refine (((hasDerivAt_pow 2 s).sub_const (a ^ 2)).div_const 2).congr_deriv ?_
      norm_num
    refine ((h1.pow (n + 1)).div_const (n + 1 : ℝ)).congr_deriv ?_
    have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)]
  · simp
  · exact (continuous_id.mul (((continuous_id.pow 2).sub continuous_const).div_const 2
      |>.pow n)).intervalIntegrable _ _

/-- A repeated radius integral is at least its part above `a`. -/
theorem rad_pow_ge {F : Field V} (hF : IsPos F) (x : V) {r : V → ℤ} {R : V → ℝ}
    (hR : R ∈ box V) {a c : ℝ} (ha : 0 ≤ a)
    (h : ∀ s, a ≤ s → s ≤ R x → c ≤ F r (update R x s)) (n : ℕ) :
    ∀ b, a ≤ b → b ≤ R x →
      ((b ^ 2 - a ^ 2) / 2) ^ n / n.factorial * c ≤ act (rad x ^ n) F r (update R x b) := by
  induction n with
  | zero =>
    intro b hab hb
    simpa using h b hab hb
  | succ n ih =>
    intro b hab hb
    have hb0 : 0 ≤ b := ha.trans hab
    let G := act (rad x ^ n) F
    have hG : IsPos G := pow_mem (rad_mem_pos x) n F hF
    rw [pow_succ' (rad x), map_mul]
    change _ ≤ act (rad x) G r (update R x b)
    rw [act_rad, shrink_apply]
    simp only [update_self, update_idem]
    have hl : Continuous fun s : ℝ => s * G r (update R x s) := continuous_line x (G r) R
    rw [← intervalIntegral.integral_add_adjacent_intervals (hl.intervalIntegrable 0 a)
      (hl.intervalIntegrable a b)]
    refine le_trans ?_ (le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha fun s hs =>
      mul_nonneg hs.1 (hG r _ (update_box hR x
        ⟨hs.1, (hs.2.trans (hab.trans hb)).trans (hR x).2⟩))))
    have h1 : ((b ^ 2 - a ^ 2) / 2) ^ (n + 1) / (n + 1).factorial * c =
        ∫ s in a..b, s * ((s ^ 2 - a ^ 2) / 2) ^ n * (c / n.factorial) := by
      rw [intervalIntegral.integral_mul_const, integral_pow_line, Nat.factorial_succ]
      push_cast
      field_simp
    rw [h1]
    refine intervalIntegral.integral_mono_on hab ?_ (hl.intervalIntegrable a b) fun s hs => ?_
    · exact (Continuous.mul (continuous_id.mul (((continuous_id.pow 2).sub
        continuous_const).div_const 2 |>.pow n)) continuous_const).intervalIntegrable _ _
    · have h2 := mul_le_mul_of_nonneg_left (ih s hs.1 (hs.2.trans hb)) (ha.trans hs.1)
      refine le_trans (le_of_eq ?_) h2
      ring

/-- A repeated radius integral of a bounded function. -/
theorem rad_pow_le {F : Field V} (x : V) {r : V → ℤ} {R : V → ℝ}
    {c : ℝ} (h : ∀ s, 0 ≤ s → s ≤ R x → F r (update R x s) ≤ c) (n : ℕ) :
    ∀ b, 0 ≤ b → b ≤ R x →
      act (rad x ^ n) F r (update R x b) ≤ (b ^ 2 / 2) ^ n / n.factorial * c := by
  induction n with
  | zero =>
    intro b hb0 hb
    simpa using h b hb0 hb
  | succ n ih =>
    intro b hb0 hb
    let G := act (rad x ^ n) F
    rw [pow_succ' (rad x), map_mul]
    change act (rad x) G r (update R x b) ≤ _
    rw [act_rad, shrink_apply]
    simp only [update_self, update_idem]
    have hl : Continuous fun s : ℝ => s * G r (update R x s) := continuous_line x (G r) R
    have h1 : (b ^ 2 / 2) ^ (n + 1) / (n + 1).factorial * c =
        ∫ s in (0 : ℝ)..b, s * ((s ^ 2 - 0 ^ 2) / 2) ^ n * (c / n.factorial) := by
      rw [intervalIntegral.integral_mul_const, integral_pow_line, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [h1]
    refine intervalIntegral.integral_mono_on hb0 (hl.intervalIntegrable 0 b) ?_ fun s hs => ?_
    · exact (Continuous.mul (continuous_id.mul (((continuous_id.pow 2).sub
        continuous_const).div_const 2 |>.pow n)) continuous_const).intervalIntegrable _ _
    · refine (mul_le_mul_of_nonneg_left (ih s hs.1 (hs.2.trans hb)) hs.1).trans_eq ?_
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end

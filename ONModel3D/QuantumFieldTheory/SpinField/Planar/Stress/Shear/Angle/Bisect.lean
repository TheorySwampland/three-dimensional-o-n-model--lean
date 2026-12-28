module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic bisection of chords of a π-periodic orbit. The argument
needs only simultaneous translation invariance of its inner products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open Real Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {h : ℝ}

/-- Gram invariance under a common change of angular origin. -/
def Stationary (f : ℝ → E) : Prop :=
  ∀ (x y t : ℝ), ⟪f (x + t), f (y + t)⟫ = ⟪f x, f y⟫

def inc (f : ℝ → E) (h t : ℝ) : E := f (t + h) - f t

theorem Stationary.norm (hs : Stationary f) (x : ℝ) : ‖f x‖ = ‖f 0‖ := by
  have he := hs 0 0 x
  rw [zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem Stationary.increment (hs : Stationary f) (h : ℝ) : Stationary (inc f h) := by
  intro x y t
  simp only [inc, inner_sub_left, inner_sub_right, add_right_comm _ t h, hs _ _ t]

omit [InnerProductSpace ℝ E] in
theorem inc_double (f : ℝ → E) (h x : ℝ) :
    inc f (2 * h) x = inc f h x + inc f h (x + h) := by
  rw [inc, inc, inc, show x + h + h = x + 2 * h by ring, add_comm (_ - _) (_ - _), sub_add_sub_cancel]

private theorem bisect_sum (hs : Stationary f) (hh : 0 ≤ cos h)
    (hb : ‖f 0 + f (2 * h)‖ ≤ 2 * cos (2 * h) * ‖f 0‖) :
    ‖f 0 + f h‖ ≤ 2 * cos h * ‖f 0‖ := by
  have hp := hs 0 h h
  rw [zero_add, ← two_mul, real_inner_comm (f (2 * h)) (f h)] at hp
  have ht := (real_inner_le_norm (f 0 + f (2 * h)) (f h)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [inner_add_left, hp, hs.norm h, cos_two_mul] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_add_sq_real, hs.norm h]
  linarith only [ht]

private theorem bisect_inner (hs : Stationary f) (h : ℝ) :
    ⟪inc f (2 * h) 0 + inc f (2 * h) h, inc f h h⟫ = ‖inc f (2 * h) 0‖ ^ 2 := by
  have he :
      ⟪inc f (2 * h) h, inc f h h⟫ = ⟪inc f (2 * h) 0, inc f h 0⟫ := by
    rw [inc_double f h h, inc_double f h 0, inner_add_left, inner_add_left]
    simpa only [zero_add] using congrArg₂ (· + ·)
      (hs.increment h 0 0 h) (hs.increment h h 0 h)
  rw [inner_add_left, he, ← inner_add_right, add_comm (inc f h h), ← real_inner_self_eq_norm_sq]
  congr 1
  rw [inc_double, zero_add]

theorem bisect (hs : Stationary f) (hh : 0 ≤ cos h)
    (hb : ‖inc f (4 * h) 0‖ ≤ 2 * cos (2 * h) * ‖inc f (2 * h) 0‖) :
    ‖inc f (2 * h) 0‖ ≤ 2 * cos h * ‖inc f h 0‖ := by
  rw [show 4 * h = 2 * (2 * h) by ring, inc_double f (2 * h), zero_add] at hb
  have hb' := bisect_sum (hs.increment (2 * h)) hh hb
  have ht := (real_inner_le_norm (inc f (2 * h) 0 + inc f (2 * h) h) (inc f h h)).trans
    (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
  rw [bisect_inner hs, (hs.increment h).norm h] at ht
  rcases (norm_nonneg (inc f (2 * h) 0)).eq_or_lt with he | he
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [ht]

/-- Start with a quarter turn. -/
def step (n : ℕ) : ℝ := π / 2 * (1 / 2) ^ n

theorem step_zero : step 0 = π / 2 := by simp [step]

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ π / 2 := by
  have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)
  exact mul_le_of_le_one_right (by positivity) h

theorem sin_step_pos (n : ℕ) : 0 < sin (step n) := by
  exact sin_pos_of_pos_of_lt_pi (step_pos n) ((step_le n).trans_lt (by linarith [pi_pos]))

theorem step_succ (n : ℕ) : 2 * step (n + 1) = step n := by
  unfold step
  rw [pow_succ]
  ring

theorem dyadic (hs : Stationary f) (hp : f π = f 0) (n : ℕ) :
    ‖inc f (2 * step n) 0‖ ≤ 2 * cos (step n) * ‖inc f (step n) 0‖ := by
  induction n with
  | zero => simp [step_zero, inc, hp, show 2 * (π / 2) = π by ring]
  | succ n ih =>
    apply bisect hs
    · exact cos_nonneg_of_neg_pi_div_two_le_of_le
        ((neg_nonpos.mpr (by positivity)).trans (step_pos _).le) (step_le _)
    rw [show 4 * step (n + 1) = 2 * (2 * step (n + 1)) by ring, step_succ]
    exact ih

theorem ratio_step (hs : Stationary f) (hp : f π = f 0) (n : ℕ) :
    ‖inc f (step n) 0‖ / sin (step n) ≤
      ‖inc f (step (n + 1)) 0‖ / sin (step (n + 1)) := by
  apply (div_le_div_iff₀ (sin_step_pos _) (sin_step_pos _)).mpr
  have ht := mul_le_mul_of_nonneg_right (dyadic hs hp (n + 1)) (sin_step_pos (n + 1)).le
  rw [← step_succ n, sin_two_mul]
  linarith only [ht]

theorem ratio_mono (hs : Stationary f) (hp : f π = f 0) :
    Monotone fun n => ‖inc f (step n) 0‖ / sin (step n) :=
  monotone_nat_of_le_succ (ratio_step hs hp)

theorem second_inc (hs : Stationary f) (hp : f π = f 0) (n : ℕ) :
    2 * sin (step n) * ‖inc f (step n) 0‖ ≤ ‖inc (inc f (step n)) (step n) 0‖ := by
  have hp' := pow_le_pow_left₀ (norm_nonneg _) (dyadic hs hp n) 2
  rw [inc_double, zero_add, norm_add_sq_real, (hs.increment _).norm (step n)] at hp'
  apply le_of_sq_le_sq _ (norm_nonneg _)
  conv_rhs => rw [inc, zero_add, norm_sub_sq_real,
    real_inner_comm, (hs.increment _).norm (step n)]
  linarith only [hp', congrArg (· * ‖inc f (step n) 0‖ ^ 2) (sin_sq_add_cos_sq (step n))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end

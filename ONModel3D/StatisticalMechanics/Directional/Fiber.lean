module

public import ONModel3D.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonal coordinates of a single spin and the height estimate
for nearby projected points, ising-ii/random.md, lines 75–86. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace

variable {N : ℕ+}

def foot (e s : Spin N) : SpinSpace N := s.val - ⟪e.val, s.val⟫_ℝ • e.val

def height (e s : Spin N) : ℝ := |⟪e.val, s.val⟫_ℝ|

theorem continuous_foot_uncurry (N : ℕ+) : Continuous (Function.uncurry (foot (N := N))) := by
  simp only [Function.uncurry_def, foot]
  fun_prop

theorem continuous_height_uncurry (N : ℕ+) :
    Continuous (Function.uncurry (height (N := N))) := by
  simp only [Function.uncurry_def, height]
  fun_prop

theorem continuous_foot (e : Spin N) : Continuous (foot e) :=
  continuous_curry e (continuous_foot_uncurry N)

theorem continuous_height (e : Spin N) : Continuous (height e) :=
  continuous_curry e (continuous_height_uncurry N)

theorem height_nonneg (e s : Spin N) : 0 ≤ height e s := abs_nonneg _

theorem norm_foot_sq_add_height_sq (e s : Spin N) : ‖foot e s‖^2 + height e s ^ 2 = 1 := by
  rw [foot, height, norm_sub_sq_real, real_inner_smul_right, real_inner_comm s.val e.val,
    norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, sq_abs]
  ring

theorem norm_foot_le (e s : Spin N) : ‖foot e s‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  linarith only [norm_foot_sq_add_height_sq e s, sq_nonneg (height e s)]

theorem height_le (e s : Spin N) : height e s ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  linarith only [norm_foot_sq_add_height_sq e s, sq_nonneg ‖foot e s‖]

theorem height_sub_le {δ : ℝ} {e s t : Spin N} (h : ‖foot e s - foot e t‖ ≤ δ) :
    |height e s - height e t| ≤ Real.sqrt (2*δ) := by
  have hh := abs_sub (height e s) (height e t)
  rw [abs_of_nonneg (height_nonneg e s), abs_of_nonneg (height_nonneg e t)] at hh
  apply Real.abs_le_sqrt
  calc
    _ ≤ |height e s ^ 2 - height e t ^ 2| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (height_nonneg e s) (height_nonneg e t)),
        ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = |‖foot e s‖^2 - ‖foot e t‖^2| := by
      rw [abs_sub_comm]
      exact congrArg abs (by linarith only
        [norm_foot_sq_add_height_sq e s, norm_foot_sq_add_height_sq e t])
    _ ≤ _ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul ((add_le_add (norm_foot_le e s) (norm_foot_le e t)).trans_eq
        one_add_one_eq_two) ((abs_norm_sub_norm_le _ _).trans h) (abs_nonneg _) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.Directional

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Period
import Mathlib.Tactic.Positivity

/-! First entry and discounted shift on a bounded sequence of
rectangular insertions. The half weight is the one in period_power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def first (x : E) : ℕ → E
  | 0 => x
  | _+1 => 0

omit [NormedSpace ℝ E] in
theorem first_bound (x : E) (n : ℕ) : ‖first x n‖ ≤ ‖x‖ := by
  cases n with
  | zero => exact le_rfl
  | succ n => simpa only [first,norm_zero] using norm_nonneg x

def inject : E →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous
    ⟨⟨fun x => Flow.Seq.of (first x) ‖x‖ (first_bound x),fun x y => by
      ext1 n
      cases n with
      | zero => rfl
      | succ n => exact (add_zero (0:E)).symm⟩,fun c x => by
        ext1 n
        cases n with
        | zero => rfl
        | succ n => exact (smul_zero c).symm⟩ 1 fun x => by
      rw [one_mul]
      exact Flow.Seq.norm_of (norm_nonneg _) (first_bound x)

def delayed (y : Flow.Seq E) : ℕ → E
  | 0 => 0
  | n+1 => (1/2:ℝ) • y n

theorem delayed_bound (y : Flow.Seq E) (n : ℕ) :
    ‖delayed y n‖ ≤ 1/2 * ‖y‖ := by
  cases n with
  | zero => rw [delayed,norm_zero]; positivity
  | succ n =>
    rw [delayed,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (y.norm_apply n) (by norm_num)

def delay : Flow.Seq E →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous
    ⟨⟨fun y => Flow.Seq.of (delayed y) (1/2*‖y‖) (delayed_bound y),fun x y => by
      ext1 n
      cases n with
      | zero => exact (add_zero (0:E)).symm
      | succ n => exact smul_add (1/2:ℝ) (x n) (y n)⟩,fun c x => by
        ext1 n
        cases n with
        | zero => exact (smul_zero c).symm
        | succ n => exact smul_comm (1/2:ℝ) c (x n)⟩ (1/2) fun x =>
      Flow.Seq.norm_of (by positivity) (delayed_bound x)

theorem delay_norm : ‖delay (E := E)‖ ≤ 1/2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y =>
    Flow.Seq.norm_of (by positivity) (delayed_bound y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end

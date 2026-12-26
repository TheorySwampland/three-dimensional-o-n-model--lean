module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Spin
import Mathlib.Tactic

/-! Lower bounds for lifted moduli and explicit complex coordinates
for the two layers of the angle graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

variable {ρ : ℝ}

private theorem coord_eq {z z' : ℂ}
    (hsq : ‖z'‖ ^ 2 = (1 - ρ) * ‖z‖ ^ 2 + ρ / 2) (ha : z'.arg = z.arg) :
    z' = (Real.sqrt ((1 - ρ) * ‖z‖ ^ 2 + ρ / 2) : ℂ) * (Circle.exp z.arg).val := by
  rw [← hsq, Real.sqrt_sq (norm_nonneg _), ← ha, Circle.coe_exp]
  exact (Complex.norm_mul_exp_arg_mul_I z').symm

private theorem norm_bounds {z z' : ℂ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (hsq : ‖z'‖ ^ 2 = (1 - ρ) * ‖z‖ ^ 2 + ρ / 2) :
    Real.sqrt (ρ / 2) ≤ ‖z'‖ ∧ Real.sqrt (1 - ρ) * ‖z‖ ≤ ‖z'‖ ∧
      ‖z'‖ ^ 2 ≤ ‖z‖ ^ 2 + ρ / 2 := by
  have h : 0 ≤ 1 - ρ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
      Real.sq_sqrt (half_pos hρ).le, hsq]
    exact le_add_of_nonneg_left (mul_nonneg h (sq_nonneg _))
  · rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt h, hsq]
    exact le_add_of_nonneg_right (half_pos hρ).le
  rw [hsq]
  exact add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ hρ.le)) _

variable (hd : Distinct a b c d) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
include hρ hρ'

theorem coord_first (s : Spin N) :
    coord a b (spin hd ρ s) =
      (Real.sqrt ((1 - ρ) * ‖coord a b s‖ ^ 2 + ρ / 2) : ℂ) * (Large.Angle.phase a b s).val :=
  coord_eq (sq_first hd hρ hρ' s) (arg_first hd hρ hρ' s)

theorem coord_second (s : Spin N) :
    coord c d (spin hd ρ s) =
      (Real.sqrt ((1 - ρ) * ‖coord c d s‖ ^ 2 + ρ / 2) : ℂ) * (Large.Angle.phase c d s).val :=
  coord_eq (sq_second hd hρ hρ' s) (arg_second hd hρ hρ' s)

theorem first_bounds (s : Spin N) :
    Real.sqrt (ρ / 2) ≤ ‖coord a b (spin hd ρ s)‖ ∧
    Real.sqrt (1 - ρ) * ‖coord a b s‖ ≤ ‖coord a b (spin hd ρ s)‖ ∧
    ‖coord a b (spin hd ρ s)‖ ^ 2 ≤ ‖coord a b s‖ ^ 2 + ρ / 2 :=
  norm_bounds hρ hρ' (sq_first hd hρ hρ' s)

theorem second_bounds (s : Spin N) :
    Real.sqrt (ρ / 2) ≤ ‖coord c d (spin hd ρ s)‖ ∧
    Real.sqrt (1 - ρ) * ‖coord c d s‖ ≤ ‖coord c d (spin hd ρ s)‖ ∧
    ‖coord c d (spin hd ρ s)‖ ^ 2 ≤ ‖coord c d s‖ ^ 2 + ρ / 2 :=
  norm_bounds hρ hρ' (sq_second hd hρ hρ' s)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end

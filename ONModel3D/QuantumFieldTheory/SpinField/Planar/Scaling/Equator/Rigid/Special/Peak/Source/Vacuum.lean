module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic compensation replaces the spherical contact subtraction
by an absolutely integrable density. The vacuum coefficient uses all
components of the vector entering its norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open MeasureTheory Metric Real Set
open QFTInfra.Foundation (Point radius)

def quadratic (x : Point 2) : ℝ := radius x ^ 2 / 4

def vacuum (U : ℝ) (x : Point 2) : ℝ := U ^ 2 / radius x ^ 6

def compensated (U : ℝ) (K : Point 2 → ℝ) (x : Point 2) : ℝ :=
  quadratic x * vacuum U x - log (1 + quadratic x) * K x

theorem quadratic_nonneg (x : Point 2) : 0 ≤ quadratic x := by unfold quadratic; positivity

theorem compensated_vacuum (U : ℝ) (x : Point 2) :
    compensated U (vacuum U) x = U ^ 2 * (logRemainder (quadratic x) / radius x ^ 6) := by
  unfold compensated vacuum logRemainder
  ring

theorem integral_radius (f : ℝ → ℝ) :
    (∫ x : Point 2, f (radius x)) = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hvol : (volume : Measure E).real (ball (0 : E) 1) = π * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  have hdim : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hnorm (x : Point 2) : ‖(WithLp.toLp 2 x : E)‖ = radius x := by
    rw [EuclideanSpace.norm_eq, radius]
    simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ = ∫ x : E, f ‖x‖ := by
      rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
        (MeasurableEquiv.toLp 2 (Point 2)).measurableEmbedding]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg f (hnorm x).symm)
    _ = (3 : ℕ) • (π * 4 / 3) • ∫ r in Ioi (0 : ℝ), r ^ 2 • f r := by
      simpa only [hdim, hvol, Nat.reduceSub] using integral_fun_norm_addHaar (volume : Measure E) f
    _ = _ := by simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

private theorem unit_integral :
    (∫ x : Point 2, logRemainder (quadratic x) / radius x ^ 6) = π ^ 2 / 6 := by
  unfold quadratic
  rw [integral_radius (fun r => logRemainder (r ^ 2 / 4) / r ^ 6)]
  have h (r : ℝ) : r ^ 2 * (logRemainder (r ^ 2 / 4) / r ^ 6) =
      logRemainder (r ^ 2 / 4) / r ^ 4 := by
    by_cases hr : r = 0
    · simp [hr]
    field_simp
  simp only [h, radial_log_integral]
  ring

theorem vacuum_integrable (U : ℝ) : Integrable (compensated U (vacuum U)) := by
  have hi : Integrable (fun x : Point 2 => logRemainder (quadratic x) / radius x ^ 6) := by
    by_contra h
    have he := unit_integral
    rw [integral_undef h] at he
    exact (show 0 < π ^ 2 / 6 by positivity).ne he
  rw [funext (compensated_vacuum U)]
  exact hi.const_mul (U ^ 2)

theorem vacuum_integral (U : ℝ) : (∫ x, compensated U (vacuum U) x) = π ^ 2 / 6 * U ^ 2 := by
  simp only [compensated_vacuum, integral_const_mul, unit_integral]
  exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

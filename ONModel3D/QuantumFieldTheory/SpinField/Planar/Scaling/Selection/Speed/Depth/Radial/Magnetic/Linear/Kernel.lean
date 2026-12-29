module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Sample
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Linear

/-! Linear kernels read an input series exactly, independently of the choice of center. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear

open Selection.Path Residue
open scoped ENNReal

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem changeOrigin_linear (L : E →L[ℝ] V) (c y : E) :
    (L.fpowerSeries c).changeOrigin y = L.fpowerSeries (c + y) := by
  have hp := ((L.hasFiniteFPowerSeriesOnBall c).changeOrigin (y := y) ENNReal.coe_lt_top).hasFPowerSeriesAt
  funext n
  rcases n with _ | _ | n
  · ext z
    exact hp.coeff_zero z
  · exact (continuousMultilinearCurryFin1 ℝ E V).injective
      (hp.hasFDerivAt.unique L.hasFDerivAt)
  · rw [(L.fpowerSeries c).changeOrigin_finite_of_finite (L.hasFiniteFPowerSeriesOnBall c).finite
      (Nat.le_add_left 2 n), ContinuousLinearMap.fpowerSeries_apply_add_two]

private theorem linear_as_id (L : E →L[ℝ] V) (c : E) :
    L.fpowerSeries c = L.compFormalMultilinearSeries (FormalMultilinearSeries.id ℝ E c) := by
  funext n
  rcases n with _ | _ | n
  · ext z
    simp
  · ext z
    simp [FormalMultilinearSeries.id_apply_one]
  · ext z
    simp

/-- A linear analytic kernel acts on every formal input coefficient. -/
theorem substitute_coeff (L : E →L[ℝ] V) (c : E) (u : FormalMultilinearSeries ℝ ℝ E)
    (k : ℕ) : (substitute (L.fpowerSeries c) c u).coeff k = L (u.coeff k) := by
  have hz : centered u = u.removeZero := by
    funext i
    rcases i with _ | i
    · rfl
    rw [FormalMultilinearSeries.removeZero_of_pos _ (Nat.succ_pos _)]
    exact ite_eq_right (Nat.succ_ne_zero _)
  unfold substitute
  rw [changeOrigin_linear, show c + (origin u - c) = origin u by abel,
    linear_as_id, hz, FormalMultilinearSeries.comp_removeZero, Restriction.linear_coeff,
    FormalMultilinearSeries.id_comp' u (origin u) (fun _ => 0) rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Vacuum
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the stereographic chart the gain at collision and the decay at
the antipode give the same integrable bound for the pairing excess
and its source variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

def contactWeight (η r : ℝ) : ℝ :=
  if r ≤ 1 then r ^ (η - 5) else (r ^ 6)⁻¹

def majorant (η : ℝ) (x : Point 2) : ℝ := quadratic x * contactWeight η (radius x)

variable {η C : ℝ} {x : Point 2}

theorem integrable_radius {f : ℝ → ℝ}
    (h : IntegrableOn (fun r => r ^ 2 * f r) (Ioi (0 : ℝ))) :
    Integrable (fun x : Point 2 => f (radius x)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hdim : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hnorm (y : Point 2) : ‖(WithLp.toLp 2 y : E)‖ = radius y := by
    rw [EuclideanSpace.norm_eq, radius]
    simp only [Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun y : E => f ‖y‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E) (f := f)]
    simpa only [hdim, Nat.reduceSub, smul_eq_mul] using h
  have ht := (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable hi
  simpa only [Function.comp_def, hnorm] using ht

theorem integrable_majorant (hη : 0 < η) : Integrable (majorant η) := by
  apply integrable_radius (f := fun r => r ^ 2 / 4 * contactWeight η r)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun r : ℝ => r ^ (η - 1)) (Ioc 0 1) :=
      Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith only [hη]))
    refine (hi.div_const 4).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have he : r ^ 4 * r ^ (η - 5) = r ^ (η - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]
      congr 1
      norm_num
      ring
    rw [contactWeight, ite_eq_left hr.2, ← he]
    ring
  · have hi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos
    refine (hi.div_const 4).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := one_pos.trans hr
    rw [contactWeight, ite_eq_right (not_le.mpr hr), Real.rpow_neg hr'.le, Real.rpow_two]
    field_simp

theorem log_quadratic_nonneg (x : Point 2) : 0 ≤ log (1 + quadratic x) :=
  log_nonneg (le_add_of_nonneg_right (quadratic_nonneg x))

theorem log_quadratic_le (x : Point 2) : log (1 + quadratic x) ≤ quadratic x :=
  sub_nonneg.mp (logRemainder_nonneg (quadratic_nonneg x))

theorem log_majorant {a : ℝ} (h : |a| ≤ C * contactWeight η (radius x)) :
    ‖-log (1 + quadratic x) * a‖ ≤ C * majorant η x := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (log_quadratic_nonneg x)]
  refine (mul_le_mul (log_quadratic_le x) h (abs_nonneg _) (quadratic_nonneg _)).trans_eq ?_
  exact mul_left_comm _ _ _

theorem quadratic_measurable : Measurable quadratic :=
  (Stress.Geometry.continuous_radius.pow 2).measurable.div_const _

theorem vacuum_measurable (U : ℝ) : Measurable (vacuum U) :=
  measurable_const.div (Stress.Geometry.continuous_radius.pow 6).measurable

theorem compensated_measurable {K : Point 2 → ℝ} (hK : Measurable K) (U : ℝ) :
    Measurable (compensated U K) :=
  (quadratic_measurable.mul (vacuum_measurable U)).sub
    ((measurable_const.add quadratic_measurable).log.mul hK)

theorem compensated_bound {K : Point 2 → ℝ} {U : ℝ}
    (h : |K x - vacuum U x| ≤ C * contactWeight η (radius x)) :
    ‖compensated U K x‖ ≤ ‖compensated U (vacuum U) x‖ + C * majorant η x := by
  have he : compensated U K x =
      compensated U (vacuum U) x + -log (1 + quadratic x) * (K x - vacuum U x) := by
    unfold compensated
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (log_majorant h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

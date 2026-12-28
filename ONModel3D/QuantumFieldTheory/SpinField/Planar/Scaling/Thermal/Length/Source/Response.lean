module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison

/-! An exact factor of one half comes from the only possible first
jump at the field vertex. The response after this jump is monotone
in the unused part of the field clock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Bridge.Graph V E)
  {t : ℝ} {q : V → ℝ}

private theorem start {r : Option V → ℝ} (hr : 0 ≤ r) (b x : V) :
    source (added G b) r none (some x) = 1/2 *
      ∫ s in (0:ℝ)..r none, source (added G b) (Function.update r none s) (some b) (some x) := by
  rw [source_step _ _ hr,ite_eq_right (by simp),zero_add,Finset.sum_eq_single (some b)]
  · rw [Prediction.jump_symm,jump]
  · intro j _ hj
    rw [other_jump _ _ hj,zero_mul]
  · simp

theorem response_bound (hq : 0 ≤ q) (ht : 0 ≤ t) (b x : V) :
    response (added G b) (table q t) (some x) none ≤
      t/2 * response (added G b) (table q t) (some b) (some x) := by
  let H := added G b
  let r := table q t
  have hr : 0 ≤ r := table_nonneg hq ht
  have hu (s : ℝ) (hs : s ∈ Set.Icc 0 (r none)) :
      source H (Function.update r none s) (some b) (some x) ≤ source H r (some b) (some x) :=
    source_mono H (Sector.update_le r none hs.2) _ _
  have he := intervalIntegral.integral_mono_on (μ := volume) (show 0 ≤ r none from ht)
    (((continuous_source H _ _).comp (Sector.continuous_section r none)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hu
  apply le_of_mul_le_mul_left _ (vacuum_pos H r)
  rw [response_comm _ _ (some x),← source_eq,mul_left_comm (vacuum H r),← source_eq,
    start G hr]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  exact (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 1/2 by norm_num)).trans_eq
    (by change (1:ℝ)/2 * (t * source H r (some b) (some x)) = _; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Graph

/-!
# Elementary comparison of finite Gibbs averages
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

omit [DecidableEq I] in
theorem sub_average (hw : Continuous W) (hf : Continuous F) (hg : Continuous G) :
    average W (fun z => F z - G z) = average W F - average W G := by
  simp only [average, sub_mul, integral_sub
    ((hf.fun_mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hg.fun_mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)), sub_div]

omit [DecidableEq I] in
theorem average_sub (hw : Positive W) (hf : Continuous F) (a : ℝ) :
    average W (fun z => a - F z) = a - average W F := by
  rw [sub_average hw.cont continuous_const hf]
  simp only [average, integral_const_mul, mul_div_cancel_right₀ _ (total_pos hw.cont hw.pos).ne']

omit [DecidableEq I] in
theorem avg_nonneg (hw : Positive W) (hf : ∀ z, 0 ≤ F z) :
    0 ≤ average W F :=
  div_nonneg (integral_nonneg fun z => mul_nonneg (hf z) (hw.pos z).le)
    (total_pos hw.cont hw.pos).le

omit [DecidableEq I] in
theorem avg_pos (hw : Positive W) (hf : Positive F) :
    0 < average W F :=
  div_pos (total_pos (hf.cont.fun_mul hw.cont) (hf.mul hw).pos) (total_pos hw.cont hw.pos)

theorem avg_le (hw : Continuous W) (hv : Continuous V)
    (hle : ∀ z, marginal S W z ≤ d * marginal S V z)
    (hf : Continuous F) (hp : ∀ z, 0 ≤ F z) (hr : Reads F S) :
    average W F ≤ d * average V F := by
  rw [← integral_marginal hw hf hr, ← integral_marginal hv hf hr]
  exact compare_integrals (continuous_marginal S hw) (continuous_marginal S hv) hf hp hle

omit [DecidableEq I] in
theorem tilted (hw : Positive W) (he : ∀ z, V z = G z * W z) (F : Table I) :
    average V F = average W (fun z => F z * G z) / average W G := by
  unfold average
  simp only [he, mul_assoc, div_div_div_cancel_right₀ (total_pos hw.cont hw.pos).ne']

omit [DecidableEq I] in
theorem inverse_tilt (hw : Positive W) (he : ∀ z, V z = G z * W z)
    (hg : Positive G) :
    average V (fun z => (G z)⁻¹) = (average W G)⁻¹ := by
  rw [tilted hw he]
  simp only [average, inv_mul_cancel₀ (hg.pos _).ne', one_mul,
    div_self (total_pos hw.cont hw.pos).ne', one_div]

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end

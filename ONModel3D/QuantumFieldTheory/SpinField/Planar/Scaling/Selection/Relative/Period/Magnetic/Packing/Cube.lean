module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Factorial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! The unit cube with its ordinary volume is the sampling law
for the continuous expansion of the initial letter kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Metric
open scoped ENNReal

def cube : Measure (Fin 3 → ℝ) := volume.restrict (closedBall 0 (1/2))

instance : IsProbabilityMeasure cube where
  measure_univ := by
    rw [cube,Measure.restrict_apply_univ,Real.volume_pi_closedBall _ (by norm_num)]
    norm_num

theorem cube_cubic : Cubic cube dist 8 := by
  intro y r hr
  have h : {x | 0 < dist x y ∧ dist x y ≤ r} ⊆ closedBall y r := fun _ hx => hx.2
  refine (Measure.restrict_le_self (μ := volume) (s := closedBall 0 (1/2)) _).trans ((measure_mono h).trans ?_)
  rw [Real.volume_pi_closedBall _ hr.le,Fintype.card_fin]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem cube_bound {k : ℕ} {α : ℝ} {d : (Fin k → Fin 3 → ℝ) → Fin k → ℝ}
    (hα : 0 ≤ α) (hu : 2*α < 3) (hd : Linked dist d) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (d x i)^(-α)) ∂Measure.pi (fun _ => cube)) ≤
      ENNReal.ofReal (rate 8 α ^ k * (k.factorial:ℝ)^(α/3)) := by
  simpa only [Fintype.card_fin] using cube_cubic.factorial
    (measurable_fst.dist measurable_snd) (by norm_num) hα hu hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end

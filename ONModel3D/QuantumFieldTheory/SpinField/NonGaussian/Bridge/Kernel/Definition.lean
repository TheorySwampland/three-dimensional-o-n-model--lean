module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint

/-! The four labelled sites, complex Wick deficit and directed background
kernel of `non-gaussianity/ratio/arm.md` and `thin/jump.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- Charges `o + z - x - y`. The labels may coincide. -/
def fourPoint (o z x y : Site) : ℝ :=
  ∫ σ, XY.re (XY.point (σ o) * XY.point (σ z) / (XY.point (σ x) * XY.point (σ y)))
    ∂ν.toMeasure

/-- The sum of the two opposite-sign pairings minus the actual correlation. -/
def deficit (o z x y : Site) : ℝ :=
  spinTwoPoint ν (x-o) * spinTwoPoint ν (y-z) +
    spinTwoPoint ν (y-o) * spinTwoPoint ν (x-z) - fourPoint ν o z x y

/-- Background `0 - y`, followed by a directed insertion from `z` to `x`. -/
def background (y z x : Site) : ℝ := fourPoint ν 0 z x y / spinTwoPoint ν y

theorem fourPoint_comm_left (o z x y : Site) :
    fourPoint ν o z x y = fourPoint ν z o x y := by
  unfold fourPoint
  apply integral_congr_ae
  filter_upwards with σ
  rw [mul_comm (XY.point (σ o)) (XY.point (σ z))]

theorem fourPoint_comm_right (o z x y : Site) :
    fourPoint ν o z x y = fourPoint ν o z y x := by
  unfold fourPoint
  apply integral_congr_ae
  filter_upwards with σ
  rw [mul_comm (XY.point (σ x)) (XY.point (σ y))]

theorem fourPoint_swap (o z x y : Site) :
    fourPoint ν o z x y = fourPoint ν x y o z := by
  unfold fourPoint
  apply integral_congr_ae
  filter_upwards with σ
  rw [← inv_div,XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end

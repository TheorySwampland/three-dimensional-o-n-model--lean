module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return

/-! # A once-advanced reading in a fixed physical row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

/-- A finite reading, returned to the whole plane and advanced by one transfer step. -/
def rowImage (X : operators Wave.Layer) (i : ℕ) (x : Whole ν) (q : ℕ × ℕ) : Whole ν :=
  step hν ((restrict ν (i, q)).adjoint (X.val (i, q) (restrict ν (i, q) x)))

theorem rowImage_bound (X : operators Wave.Layer) (i : ℕ) (x : Whole ν) (q : ℕ × ℕ) :
    ‖rowImage hν X i x q‖ ≤ ‖X.val (i, q)‖ * ‖x‖ := by
  let R := restrict ν (i, q)
  let T := X.val (i, q)
  have hr : ‖R x‖ ≤ ‖x‖ :=
    (R.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν (i, q)))
  have hb : ‖R.adjoint (T (R x))‖ ≤ ‖T (R x)‖ :=
    (R.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (back_bound ν (i, q)))
  calc
    _ ≤ ‖R.adjoint (T (R x))‖ :=
      ((step hν).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (step_norm hν))
    _ ≤ ‖T (R x)‖ := hb
    _ ≤ ‖T‖ * ‖R x‖ := T.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel

/-! An invariant drive yields an invariant bounded solution on the entire integer axis. Invertibility removes the need for a choice of an initial state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Selection.Network.Flow.Slot (Line)
open scoped Ring

namespace Price

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T G : H →L[ℝ] H} {x : Line H} {b : ℤ → H}

theorem invariant_recursion (hu : IsUnit (1-Line.move 1 T)) (hc : ∀ y, G (T y) = T (G y))
    (hs : ∀ n, x n = T (x (n-1)) + b (n-1)) (hb : ∀ n, G (b n) = b n) :
    ∀ n, G (x n) = x n := by
  let A := 1-Line.move 1 T
  have he (n : ℤ) : x n - T (x (n-1)) = b (n-1) := by
    rw [hs n,add_sub_cancel_left]
  have hy : A (Line.move 0 G x) = A x := by
    refine BoundedContinuousFunction.ext fun n => ?_
    change G (x (n-0)) - T (G (x (n-1-0))) = x n - T (x (n-1))
    rw [sub_zero,sub_zero,← hc,← map_sub,he,hb]
  have hinv (y : Line H) : A⁻¹ʳ (A y) = y :=
    congrArg (fun L : Line H →L[ℝ] Line H => L y) (Ring.inverse_mul_cancel A hu)
  have hx := (hinv (Line.move 0 G x)).symm.trans ((congrArg (fun y => A⁻¹ʳ y) hy).trans (hinv x))
  intro n
  simpa only [Line.move_apply,sub_zero] using congrArg (fun z : Line H => z n) hx

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

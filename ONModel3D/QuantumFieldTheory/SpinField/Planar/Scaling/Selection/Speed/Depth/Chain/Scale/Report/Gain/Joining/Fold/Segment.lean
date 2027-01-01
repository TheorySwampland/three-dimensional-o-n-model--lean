module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! Simultaneous partial sums on a discounted sequence. The same
operator works for positive and negative period shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {θ : ℝ} {L : B}

def segment (θ : ℝ) : Flow.Seq B →L[ℝ] Flow.Seq B :=
  (ContinuousLinearMap.id ℝ (Flow.Seq B) - Flow.delay θ 1)⁻¹ʳ

variable [CompleteSpace B]

theorem segment_step (hθ : |θ| * ‖(1:B)‖ < 1) (v : Flow.Seq B) :
    segment θ v - Flow.delay θ 1 (segment θ v) = v :=
  congrArg (fun L : Flow.Seq B →L[ℝ] Flow.Seq B => L v)
    (Ring.mul_inverse_cancel _ (Flow.delay_unit hθ))

theorem segment_sum (hθ : |θ| * ‖(1:B)‖ < 1) {v : Flow.Seq B} {u : ℕ → B}
    (hv : ∀ i, v i = θ^i • u i) (n : ℕ) :
    segment θ v n = θ^n • ∑ i ∈ range (n+1), u i := by
  have h (m : ℕ) := congrArg (fun s : Flow.Seq B => s m) (segment_step hθ v)
  induction n with
  | zero =>
    have hz : segment θ v 0 - 0 = v 0 := h 0
    rw [sub_zero,hv] at hz
    rw [sum_range_one]
    exact hz
  | succ n ih =>
    have hs : segment θ v (n+1) - θ • (segment θ v n * 1) = v (n+1) := h (n+1)
    rw [mul_one,ih,smul_smul,← pow_succ',hv] at hs
    rw [sum_range_succ,smul_add]
    exact (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end

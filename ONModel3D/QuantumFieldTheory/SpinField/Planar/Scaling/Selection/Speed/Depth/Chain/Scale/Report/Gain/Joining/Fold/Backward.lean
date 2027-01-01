module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Segment

/-! Moving backwards by n+1 periods costs the negative of the
first n+1 inverse powers. Invertibility is only needed locally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {θ : ℝ} {L : B}

def negative_charge (θ : ℝ) (L : B) : Flow.Seq B :=
  -segment θ (Flow.powers θ (L⁻¹ʳ))

section

variable {R : Type*} [Ring R] {x : R}

theorem inverse_segment (hx : IsUnit x) (n : ℕ) :
    x⁻¹ʳ^(n+1) * ∑ i ∈ range (n+1), x^i =
      ∑ i ∈ range (n+1), x⁻¹ʳ^(i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ range (n+1+1), x^i = x * (∑ i ∈ range (n+1), x^i) + 1 := by
      rw [sum_range_succ',mul_sum,pow_zero]
      simp only [pow_succ']
    rw [h,mul_add,mul_one,← mul_assoc,show x⁻¹ʳ^(n+1+1) * x = x⁻¹ʳ^(n+1) by
      rw [pow_succ _ (n+1),mul_assoc,Ring.inverse_mul_cancel _ hx,mul_one],ih,
      sum_range_succ _ (n+1)]

end

variable [CompleteSpace B]

theorem negative_apply (hθ : |θ| * ‖(1:B)‖ < 1) (h : |θ| * ‖L⁻¹ʳ‖ < 1)
    (hu : IsUnit L) (n : ℕ) :
    negative_charge θ L n = θ^n • geometric L (.negSucc n) := by
  change -(segment θ (Flow.powers θ L⁻¹ʳ) n) = _
  rw [segment_sum hθ (u := fun j => L⁻¹ʳ^(j+1)) (Flow.powers_apply h),geometric,
    inverse_segment hu,smul_neg]

theorem negative_analytic (h : |θ| * ‖L⁻¹ʳ‖ < 1) (hu : IsUnit L) :
    AnalyticAt ℝ (negative_charge θ) L := by
  have hi : AnalyticAt ℝ Ring.inverse L := by
    obtain ⟨e,rfl⟩ := hu
    exact analyticAt_inverse e
  exact (((segment θ).analyticAt _).comp ((Flow.powers_analytic h).comp hi)).neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end

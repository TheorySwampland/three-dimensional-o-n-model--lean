module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Derivative

/-! The smoothed translation is recovered by moving the first probe.
Any integrable reading that does not use the two extra reports pairs
instead with the product of the two smoothed magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X : Observable} {f g : RealTest} {h : ℝ}

theorem average_mul (f g : RealTest) (c : ℝ) (D : Point 2 → Point 2 → ℝ) :
    average f g (fun x y => c * D x y) = c * average f g D := by
  unfold average
  simp only [mul_left_comm _ c, integral_const_mul]

theorem average_signal (z : Spacing → Spacing) (b : Spacing) (hh : 0 < h)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hX : Integrable X ν.toMeasure) :
    average f g (fun x y => ∫ σ, X σ * (signal z b h x σ *
      signal z b h y σ) ∂ν.toMeasure) =
      ∫ σ, X σ * Smoothing.pair z b f g hf hg h σ ∂ν.toMeasure := by
  rw [integrate_two hf hg (continuous_signal _ _ _) (continuous_signal _ _ _) hX]
  simp only [integrate_signal z b hh hf, integrate_signal z b hh hg, Smoothing.pair]

/-- Both probe reports are here written in their physical units. -/
def variation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (u : Test) (h : ℝ)
    (x y : Point 2) : ℝ :=
  u.speed * ∫ σ, speed z b h 0 x σ * signal z b h y σ ∂ν.toMeasure

theorem average_variation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (u : Test) (hh : 0 < h) :
    average u.left u.right (variation ν z b u h) = Smoothing.translation ν z b u h := by
  have he := integrate_two (ν := ν) u.compact_left u.compact_right
    (continuous_speed z b h 0) (continuous_signal z b h) (integrable_const (1:ℝ))
  simp only [one_mul, integrate_speed z b hh u.compact_left,
    integrate_signal z b hh u.compact_right, neg_mul, integral_neg] at he
  unfold variation Smoothing.translation
  rw [average_mul, he, neg_mul, mul_neg]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end

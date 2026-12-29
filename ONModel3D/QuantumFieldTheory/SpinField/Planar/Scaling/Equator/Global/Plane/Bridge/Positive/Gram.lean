module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
public import ONModel3D.StatisticalMechanics.CenterPlane.GramEquality
import all ONModel3D.StatisticalMechanics.CenterPlane.Reflection

/-! Conditional reflection positivity of finite free cubes on the actual
zero-time angle sigma algebra, for observations on the lower side. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open MeasureTheory
open StatisticalMechanics StatisticalMechanics.Stiffness.Markov
open CenterPlane

theorem sample_reflects (n : ℕ) : Reflects 0 (sample n) :=
  CenterPlane.reflects_box 0 NonGaussian.betaChi n PhaseDiagram.XY.axis

theorem sample_positive (n : ℕ) : Positive 0 (sample n) :=
  CenterPlane.positive_box 0 NonGaussian.betaChi n PhaseDiagram.XY.axis

variable {F : C(SpinConfiguration 2, ℝ)}

theorem half (hd : DependsOn (⇑F) (lower 0 0)) :
    DependsOn (⇑(reflected 0 F)) {x : Site | 0 ≤ x 0} := by
  intro σ τ he
  apply hd
  intro x hx
  apply he
  change 0 ≤ QFTInfra.LatticeMaximalCorrelation.axisReflection 0 0 x 0
  simpa only [QFTInfra.LatticeMaximalCorrelation.axisReflection, Function.update_self,
    zero_sub, neg_nonneg] using (show x 0 ≤ 0 from hx)

/-- Keep the linear coefficient on the original half of the cube. -/
theorem quadratic (n : ℕ) (hd : DependsOn (⇑F) (lower 0 0)) :
    ∀ᵐ σ ∂(sample n).toMeasure, ∀ t : ℝ,
      0 ≤ gram (sample n) 0 (reflected 0 F) (reflected 0 F) σ +
        2 * t * (sample n).toMeasure[⇑F | observed 2 (level 0 0)] σ + t ^ 2 := by
  have h₁ : DependsOn (⇑(1 : C(SpinConfiguration 2, ℝ))) {x : Site | 0 ≤ x 0} :=
    fun _ _ _ => rfl
  have he : gram (sample n) 0 1 1 = fun _ => 1 := by
    rw [gram_one]
    exact condExp_const (observed_le 2 (plane 0)) (1 : ℝ)
  filter_upwards [conditional_gram (sample_reflects n) (sample_positive n) (half hd) h₁,
    (sample_reflects n).condExp_reflected F] with σ hg hσ
  intro t
  have hh := hg t
  rw [he, mul_one, gram_one, hσ] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end

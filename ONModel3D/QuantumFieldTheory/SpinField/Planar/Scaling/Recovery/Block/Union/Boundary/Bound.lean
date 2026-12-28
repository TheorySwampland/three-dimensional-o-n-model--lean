module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cluster.Unit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Every nonzero magnetic cluster law has bounded second moment in the
physical L² norm, uniformly in tests supported in a fixed ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U : Set (Point 2)} {f : SpinTest 2}

theorem Supported.compact {k : ℕ} (h : Supported k f) : HasCompactSupport ⇑f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) ((k:ℝ)+1)) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact h x (subset_tsupport _ hx)

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SpinTest 2, Supported k f →
      Integrable (fun ω : Field 2 => (ω f)^2) μ.toMeasure ∧
        (∫ ω : Field 2, (ω f)^2 ∂μ.toMeasure) ≤ C * ∫ x, ‖f x‖^2 := by
  obtain ⟨w,A,_,hA,_,he,hw⟩ := Cluster.extension hν hS ha h hμ
  have hp := mul_pos zero_lt_two (constant_pos k hA)
  refine ⟨_,hp,fun f hf => Integral.limit hS ha h hf.compact hp ?_⟩
  filter_upwards [he,(Ratio.tendsto_atBot_of_vanishing ha).eventually hw] with i hi h₀
  have ht := h₀.1
  rw [hi] at ht
  exact energy hν hS hA ht hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end

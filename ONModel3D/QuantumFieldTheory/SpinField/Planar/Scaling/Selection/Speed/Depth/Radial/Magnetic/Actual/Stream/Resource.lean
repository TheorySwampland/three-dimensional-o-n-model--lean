module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Physical

/-! All physical thresholds are taken before the choice of a
degree, a window or a pair of moment orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier.Balance (ForwardExpansion PosteriorExpansion
  physical_forward physical_posterior)

local notation "Ω" => SpinConfiguration 2

def Resource (ν : ProbabilityMeasure Ω) (δ : ℝ) : Prop :=
  ∃ η ε ξ τ : ℝ, δ ≤ η ∧ δ ≤ ε ∧ δ ≤ ξ ∧ δ ≤ τ ∧
    Update.Ring.Physical ν η ∧ PosteriorExpansion ν ε ∧
    ForwardExpansion ν ξ ∧ Residual.Rough ν τ

variable {ν : ProbabilityMeasure Ω} {δ : ℝ}

theorem resource (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c > (0:ℝ), ∀ δ ≤ c, Resource ν δ := by
  obtain ⟨η,hη,hr⟩ := Update.Ring.physical hν
  obtain ⟨ε,hε,hp⟩ := physical_posterior hν
  obtain ⟨ξ,hξ,hf⟩ := physical_forward hν
  obtain ⟨τ,hτ,ht⟩ := Residual.rough hν
  refine ⟨min (min η ε) (min ξ τ),lt_min (lt_min hη hε) (lt_min hξ hτ),fun δ hδ => ?_⟩
  simp only [le_min_iff] at hδ
  exact ⟨η,ε,ξ,τ,hδ.1.1,hδ.1.2,hδ.2.1,hδ.2.2,hr,hp,hf,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end

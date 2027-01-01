module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Resource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Exchange

/-! A common threshold for the comparison at every degree.
The initial sweep and the nonlinear expansions may use different
sensor parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Exchange)
open Chain.Scale.Report.Gain.Carrier.Balance (physical_exchange)

local notation "Ω" => SpinConfiguration 2

def Admits (ν : ProbabilityMeasure Ω) (ε δ : ℝ) : Prop :=
  Stream.Resource ν δ ∧ (∃ η ≥ ε, Residual.Begins ν η) ∧ (∃ η ≥ δ, Exchange ν η)

theorem threshold {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c > (0:ℝ), ∀ {ε δ : ℝ}, ε ≤ c → δ ≤ c → Admits ν ε δ := by
  obtain ⟨a,ha,h⟩ := Stream.resource hν
  obtain ⟨b,hb,h'⟩ := Residual.begins hν
  obtain ⟨d,hd,h''⟩ := physical_exchange hν
  refine ⟨min a (min b d),lt_min ha (lt_min hb hd),fun hε hδ => ?_⟩
  simp only [le_min_iff] at hδ hε
  exact ⟨h _ hδ.1,⟨b,hε.2.1,h'⟩,d,hδ.2.2,h''⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end

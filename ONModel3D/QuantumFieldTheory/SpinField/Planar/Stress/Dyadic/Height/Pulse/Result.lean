module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Obtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Uniform

/-! # Local variation after averaging the private heights

The estimates apply under either the critical charge regularity
bound or the thermal growth hypothesis. The residual comparison
and the single-family shell estimates enter separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius
open Filter

variable {ν : Grid.Law} {η c C : ℝ}

theorem localEstimate_of_regular (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hc : 0 < c)
    (hreg : ∀ R, Charge.Regular (boxSum ν) (3/2+η) c R)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hr : ResidualFamily ν) :
    ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ := by
  intro ξ hξ
  exact Band.Obtains.local_regular (Band.obtains hν) hν hη hc hreg hA hr hξ

theorem localEstimate_of_residual (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hc : 0 < c) (hg : Scaling.Thermal.Reheat.Growth η c C)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hr : ResidualFamily ν) :
    ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ := by
  intro ξ hξ
  exact Band.Obtains.local_growth (Band.obtains hν) hν hη hc hg hA hr hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end

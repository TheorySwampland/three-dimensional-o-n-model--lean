module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Result

/-!
# Annular comparison from the white-panel estimate

The two versions use the critical charge condition or its thermal
growth counterpart.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior


variable {ν : Grid.Law} {η c C : ℝ}

theorem uniform_of_regular (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : ∀ R, Charge.Regular (boxSum ν) (3/2 + η) c R)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hr : ResidualFamily ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
      ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Uniform ν (Grid.Window.standard k hk) k D a P ∧
        Nets.SectorBound ν (Grid.Window.standard k hk) k D a P 3 :=
  uniform_from_local hν ht (localEstimate_of_regular hν hη hc hg hA hr)

theorem uniform_of_residual (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : Scaling.Thermal.Reheat.Growth η c C)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hr : ResidualFamily ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
      ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Uniform ν (Grid.Window.standard k hk) k D a P ∧
        Nets.SectorBound ν (Grid.Window.standard k hk) k D a P 3 :=
  uniform_from_local hν ht (localEstimate_of_residual hν hη hc hg hA hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end

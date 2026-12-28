module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Regular

/-!
# Local and annular control in the given conformal scaling limit

The strict magnetic exponent supplies the regularity needed for
both parts of the local comparison. All choices keep the input
state and magnetic normalization fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Height.Distance Block
open scoped ENNReal Classical


open Critical.Interaction Scaling QFTInfra.Field.CorrelationFunction

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem localEstimate (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hs : ResidualSplit ν) :
    ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ := by
  obtain ⟨η,L,hη,hL,hg⟩ := Displacement.strict_regular hν hS h
  exact localEstimate_of_regular hν hη hL hg hA (residualFamily_regular hν ht hη hL hg hs)

theorem localEstimate_of_limit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) :
    ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ :=
  localEstimate hν ht hS h hA (residualSplit hν)

theorem uniform_of_limit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
      ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Uniform ν (Grid.Window.standard k hk) k D a P ∧
        Nets.SectorBound ν (Grid.Window.standard k hk) k D a P 3 :=
  uniform_from_local hν ht (localEstimate_of_limit hν ht hS h hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end

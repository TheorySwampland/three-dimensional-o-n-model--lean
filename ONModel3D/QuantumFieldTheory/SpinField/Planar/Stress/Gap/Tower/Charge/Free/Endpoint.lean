module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Result

/-! # The two endpoint tests from the magnetic collision coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    {P : System ν z n E} {c : Part}

theorem Realization.endpoint (F : Realization P Δ B)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : ∀ (x : P.carrier) (_ : x ∈ P.quotient.space 3) (d : ℝ) (m : ℕ),
      Tier.Aligned F.symmetry.J c x → F.action.Primary d x → F.action.Spin m x →
      Class.Endpoint m d → F.action.laplace x = 0 → Chart.CollisionTest F x) :
    EndpointTest P F c := by
  constructor
  · intro x d m ha hp hs he hl
    exact Chart.pair P.free hS h F.readings.twist F x.property hp hl
      (hc x x.property d m ha hp hs he hl)
  intro x ha hp hs U hu _ _
  exact F.angular hS h ha hp hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end

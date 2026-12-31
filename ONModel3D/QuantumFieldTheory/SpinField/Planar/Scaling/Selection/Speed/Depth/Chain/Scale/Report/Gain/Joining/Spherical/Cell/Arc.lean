module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Marked

/-! The real arc needed for the two-color projection uses only the actual field, fixed-label convergence and arbitrary finite cutoffs. The fourth moment is needed at just one fixed probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Equator.Rigid (normalizedKernel normalizedLaw)
open scoped Topology

def fourth (Q : FieldLaw 2) (ψ : RealTest) : ℝ :=
  ∫ ω, (ω (componentTest (N := 2) 0 ψ))^4 ∂Q.toMeasure

def Arc {I : Type*} (l : Filter I) (Q : FieldLaw 2) (Δ : ℝ)
    (ψ : RealTest) (P : I → FieldLaw 2) (δ : I → ℝ) : Prop :=
  Tendsto δ l (𝓝 Δ) ∧
  (∀ᶠ i in l, fourth (P i) ψ ≤ fourth (normalizedLaw Q) ψ + 1) ∧
    ∃ (k : I → Kernel 2) (G : I → Reference.Source),
      PointLimit l k (normalizedKernel Q) ∧ CompactBound l k δ ∧ Arbitrary l k δ Q Δ ∧
      ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i) ∧
        Interaction.OrthogonalLaw (P i)

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bound

/-! The angular hypothesis and the scalar remainder now both follow
from the fixed magnetic scaling limit. Primary covariance and the
divergence identity require no further collision estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter ScalarStressKernel

open Conservation (Permutes Smooth)
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {S : LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem highModes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : HighModes K :=
  highModes_of_shell (magneticExtension_conformal hν hS h) (Shear.deficit_seq hν hS h)

theorem angular_of_splitting
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Regular G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (hd : charge Δ B ≠ 0) :
    Angular G Δ :=
  angular_of_modes hν hS h hm hc he hr hg hs hd (highModes hν hS h)

theorem isConformal_of_splitting
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) :
    G.IsConformal (fun _ => Δ) :=
  conformal_of_highModes hν hS h hm hc he hr hg hs (highModes hν hS h)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

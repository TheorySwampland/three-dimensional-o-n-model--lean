module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

/-! Wick comparison for the precise normalization of a supplied magnetic
scaling limit. Distinct positions include words of arbitrary length. -/

open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

theorem wordBound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : WordBound μ :=
  WordBound.of_tendsto h.convergence (Eventually.of_forall (Compact.law_wordBound hν hS z))

theorem kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    0 ≤ K n l x ∧ K n l x ≤
      pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) Finset.univ := by
  have hw := wordBound hν hS h
  refine ⟨Compact.kernel_nonneg h.reconstruction.1 h.separated hw l x hx,
    Compact.kernel_le h.reconstruction.1 h.separated hw ?_ l x hx⟩
  intro f g
  simpa only [powerKernel, ite_true] using! (h.normalized 0 0 f g).2.2

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

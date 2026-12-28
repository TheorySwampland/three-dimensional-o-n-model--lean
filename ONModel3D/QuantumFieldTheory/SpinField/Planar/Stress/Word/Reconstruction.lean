module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Tensor

/-! Fixed stress reference words from magnetic values and local comparison.

Each tensor slot is split into a pair of magnetic slots. The induction uses
the same lattice state, field unit and calibration at every order. Cauchy
convergence of the positive-width limits is a consequence of the comparison
for all shrinking physical widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}
  {l : Fin n → Fin 2 ⊕ Tensor} {a : ℕ → Spacing}

variable {ε C H : ℝ} {T : Insertion}

/-- Fixed reference readings have a joint limit on every distinct tuple. -/
theorem referenceValue (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) :
    ReferenceValue ν Δ B z D (referenceKernel ν Δ B z D) :=
  referenceValue_of_reads (canonical_reads hν hS h hD (approximates hν hD hε hf hs hspin hw))

/-- Every allowed basic reading has the value prescribed by this same kernel. -/
theorem basicValue (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) :
    BasicValue ν Δ B z D (correlations (referenceKernel ν Δ B z D)) :=
  (referenceValue hν hS h hD hε hf hs hspin hw).basicValue hν hS h hD hε hf hs hspin hw

/-- All point splittings, with arbitrary reference spectators, have limits. -/
theorem pointSplitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) :
    HasPointSplitting (referenceKernel ν Δ B z D) Δ B :=
  canonical_pointSplitting hν hS h hD (approximates hν hD hε hf hs hspin hw)

/-- A prescribed conformal tensor necessarily agrees at all separated
points with the kernel reconstructed without that tensor. -/
theorem tensor_eq_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) (ht : IsConformalStressTensor μ K Δ B G T)
    (u : Fin n → Fin 2 ⊕ Tensor) {y : Config 2 n} (hi : Function.Injective y) :
    G n u y = referenceKernel ν Δ B z D n u y :=
  (referenceValue_of_tensor hν hS h hD hε hf hs hspin hw ht).eq_referenceKernel u hi

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

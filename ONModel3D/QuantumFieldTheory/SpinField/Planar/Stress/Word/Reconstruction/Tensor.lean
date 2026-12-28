module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Transfer

/-! Recovery of the prescribed conformal stress kernel by fixed reference readings. -/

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

theorem approximates (hν : IsFreeBoundaryState betaChi ν) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) : Approximates ν Δ B z D := by
  intro m b x y p q hb hx hy hi A hA u R hR
  have ht := grow_sub_reference hν hD hε hf hs hspin hw hb hx hy hi hA hR u
  exact ht.congr fun k => congrArg (· - fixed ν Δ B z D b A u x y k)
    (growing_eq ν Δ B z D b A u x y R k).symm

/-- The same fixed templates read the given conformal stress tensor on every
vanishing mesh, including nonsymmetric matrix arguments. -/
theorem reads_of_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) (ht : IsConformalStressTensor μ K Δ B G T) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Reads ν Δ B z D G l :=
  reads_of_splitting hν hS h hD (approximates hν hD hε hf hs hspin hw)
    ht.magnetization ht.conformal.permutation (isPolarized_of_conserved ht.conformal.stress)
    ht.splitting

theorem referenceValue_of_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) (ht : IsConformalStressTensor μ K Δ B G T) :
    ReferenceValue ν Δ B z D G :=
  referenceValue_of_reads (reads_of_tensor hν hS h hD hε hf hs hspin hw ht)

/-- The limit also holds for mixed schedules, probes and labeled spins. -/
theorem basicValue_of_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (hw : WallComparison ν) (ht : IsConformalStressTensor μ K Δ B G T) :
    BasicValue ν Δ B z D (correlations G) :=
  (referenceValue_of_tensor hν hS h hD hε hf hs hspin hw ht).basicValue
    hν hS h hD hε hf hs hspin hw

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

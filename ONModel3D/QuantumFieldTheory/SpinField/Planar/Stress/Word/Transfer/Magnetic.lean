module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Holomorphic disks for real magnetic readings in the given conformal scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Critical.Interaction Scaling MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing} {m : ℕ}

/-- No hypothesis on the tensor, its calibration or a wall comparison is needed. -/
theorem spin_cutFamily (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (l : Fin m → Fin 2) :
    Chart.CutFamily a (fun k x => (z (a k)).val ^ m * spinMoment ν l x) :=
  magnetic_cutFamily (NonGaussian.Threshold.reflected hν).1
    (spinKernelLimit_of_conformal hν hS h) ha l

theorem spin_word_cutFamily (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) (l : Fin m → Fin 2)
    (B : ℝ) (D : Calibration) :
    Chart.CutFamily a (fun k => word ν Δ B z D (a k) k (Slot.spin ∘ l)) := by
  change Chart.CutFamily a (fun k => productWord ν (magnetic z (a k) l))
  have he (k : ℕ) : productWord ν (magnetic z (a k) l) =
      fun x => (z (a k)).val ^ m * spinMoment ν l x :=
    funext (productWord_magnetic ν z (a k) l)
  simp only [he]
  exact spin_cutFamily hν hS h ha l

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

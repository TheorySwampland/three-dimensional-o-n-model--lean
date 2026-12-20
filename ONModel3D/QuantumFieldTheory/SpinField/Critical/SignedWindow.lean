module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CellProfile
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointLimit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection

/-! The same subsequence works for the joint labelled distributions
and for positive variance on every nonzero real Schwartz window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {μ : FieldLaw N} {a : ℕ → Spacing}

/-- No extraction or positivity restriction on the test is required
once the vector field and its mixed moments converge in these units. -/
theorem IsCriticalSpinState.nondegenerate_of_reflection (hν : IsCriticalSpinState ν)
    (hr : IsReflectionPositiveState ν.toMeasure) {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
    (hF : IsLatticeField (varianceUnit ν hg) F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) : IsNondegenerate μ :=
  (lowFrequency_of_reflection hr hν.symmetric hg).nondegenerate
    (mul_pos fejerConstant_pos (by norm_num)) (by norm_num) hν hF ha hl

/-- The law, its full mixed moments and reflection inequalities all
use the given mesh after one common strictly increasing extraction. -/
theorem exists_joint_nondegenerate_subseq (hν : IsCriticalSpinState ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : IsLatticeField (varianceUnit ν hp.twoPoint_nonneg) F)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N),
      StrictMono k ∧ Vanishing (a ∘ k) ∧
      HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
      IsNondegenerate μ ∧ RepresentsMoments μ M ∧
      JointConvergence ν (a ∘ k) M jointFilter ∧ JointReflectionPositive M := by
  obtain ⟨k,μ,M,hk,hv,hl,hm,h,hpos,_⟩ := exists_joint_subseq hν hp he hr.cubic
    (timeReflection_of_axis (hr.axis 0 0)) hF a ha
  exact ⟨k,μ,M,hk,hv,hl,hν.nondegenerate_of_reflection hr hF hv hl,hm,h,hpos⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

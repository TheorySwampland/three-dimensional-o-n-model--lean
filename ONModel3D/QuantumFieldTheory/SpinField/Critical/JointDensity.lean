module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointRegion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chart

/-! A single measurable density family away from collisions. Use the
same Radon measure for each word in every extension of its labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (RepresentsJointMeasure separatedJointDensity measurable_separatedJointDensity
    separatedJointDensity_nonneg isOpen_separatedConfigRegion
    ae_separatedJointDensity_le_of_restrict_le integral_separatedJointDensity
    absolutelyContinuous_injective_of_separated_le)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {i : Fin N}

theorem JointConvergence.separatedDensity (h : JointConvergence ν a M L)
    (ha : Vanishing a) (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : LatticeSourceEstimate ν i)
    {ρ : ∀ n, (Fin n → Fin N) → Measure (Config 2 n)}
    (hρ : ∀ l : Rotation.LabelChoice N, ∀ n,
      RepresentsJointMeasure (fun m => M m (l m)) n (ρ n (l n))) :
    Rotation.Represents M (fun n l => separatedJointDensity (ρ n l)) := by
  intro l n
  let : (ρ n (l n)).Regular := (hρ l n).1
  have hdom := h.measure_le_separated ha hr hs hp he l (hρ l n)
  refine ⟨measurable_separatedJointDensity _,separatedJointDensity_nonneg _,?_,?_⟩
  · intro R r hr'
    obtain ⟨C,hC⟩ := hdom R r hr'
    exact ⟨C,ae_separatedJointDensity_le_of_restrict_le
      (isOpen_separatedConfigRegion ..).measurableSet C hC⟩
  · intro f hf hdis
    obtain ⟨hi,hm⟩ := (hρ l n).2 f hf
    obtain ⟨hg,hg'⟩ := integral_separatedJointDensity
      (absolutelyContinuous_injective_of_separated_le _ hdom) f hi hdis
    exact ⟨hg,hm.trans hg'⟩

theorem JointConvergence.exists_separatedDensity (h : JointConvergence ν a M L)
    (ha : Vanishing a) (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : LatticeSourceEstimate ν i) :
    ∃ K : Rotation.Kernel N, Rotation.Represents M K := by
  obtain ⟨ρ,hρ⟩ := h.exists_jointMeasure hp
  exact ⟨_,h.separatedDensity ha hr hs hp he hρ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

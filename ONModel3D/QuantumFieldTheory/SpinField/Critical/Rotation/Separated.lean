module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngularStep
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.ChartDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Rigidity

/-! Proper rotations of every separated compact test, with all
component labels retained. The density representative and the angular
induction are conclusions for the given joint limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {a : ℕ → Spacing}
  {μ : FieldLaw N} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {K : Kernel N}

theorem Represents.separated (hd : Represents M K) (hm : RepresentsMoments μ M)
    (hr : JointMirrors M) (hb : JointSeparatedBound μ) (hg : JointInsertionChainBound μ)
    (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν) (hs : IsSpinSymmetric ν) :
    SeparatedRotations M := by
  obtain ⟨_,hK⟩ := hd.exists_chart hm hr hb
  exact hK.separated h hc hs (hK.sorted hm hr hg)

theorem separated_of_joint (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (hm : RepresentsMoments μ M) (hb : JointSeparatedBound μ) (hg : JointInsertionChainBound μ)
    (hd : ∃ K, Represents M K) : SeparatedRotations M := by
  obtain ⟨_,hK⟩ := hd
  exact hK.separated hm (JointMirrors.of_joint h hr hp he ha) hb hg h hr.cubic hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end

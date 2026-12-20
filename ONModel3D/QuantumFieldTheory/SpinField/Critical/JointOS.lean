module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointRotation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignedWindow
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cluster

/-! Combine the arbitrary-mesh extraction with the contact extension,
reflection positivity and full Schwartz clustering. The remaining
rotation input is restricted to separated compact configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {a : ℕ → Spacing}
  {μ : FieldLaw N} {M : MomentFamily N}

theorem JointConvergence.os_of_separated (h : JointConvergence ν a M jointFilter)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (ha : Vanishing a)
    (hm : RepresentsMoments μ M) (hsep : SeparatedRotations M) : IsOSMultiplet M :=
  h.os_of_rotation hr hp he ha hm (h.proper_rotation hr hs hp he ha hsep)

theorem exists_joint_os_subseq_of_separated (hν : IsCriticalSpinState ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : IsLatticeField (varianceUnit ν hp.twoPoint_nonneg) F)
    (hsep : ∀ b M, Vanishing b → JointConvergence ν b M jointFilter → SeparatedRotations M)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N),
      StrictMono k ∧ Vanishing (a ∘ k) ∧
      HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
      IsNondegenerate μ ∧ RepresentsMoments μ M ∧
      JointConvergence ν (a ∘ k) M jointFilter ∧ IsOSMultiplet M := by
  obtain ⟨k,μ,M,hk,hv,hl,hd,hm,h,_⟩ := exists_joint_nondegenerate_subseq hν hp he hr hF a ha
  exact ⟨k,μ,M,hk,hv,hl,hd,hm,h,h.os_of_separated hr hν.symmetric hp he hv hm (hsep _ _ hv h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

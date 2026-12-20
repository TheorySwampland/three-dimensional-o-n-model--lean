module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Wightman
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignedWindow
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection
import ONModel3D.StatisticalMechanics.Ising.Critical

/-! One-label interface to the existing universal scalar reconstruction
on the given mesh, unit and limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QFTInfra.WightmanAxiom
open StatisticalMechanics.Ising StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}
  {F : Spacing → SpinConfiguration 1 → Field 1} {a : ℕ → Spacing}
  {M : MomentFamily 1} {μ : FieldLaw 1}

theorem reflection (hν : IsCriticalSpinState ν) : IsReflectionPositiveState ν.toMeasure := by
  have hu : UniqueIsotropic 1 (criticalBeta 1) :=
    fun _ h _ k => critical_gibbs_unique h.2.1 k.2.1
  have he : ν = isotropicState 1 (criticalBeta 1) :=
    critical_gibbs_unique hν.gibbs (isotropicState_spec _ _).2.1
  rw [he]
  exact reflectionPositive_of_isotropic hu hν.positive.le (he ▸ hν.pure)

theorem limit (hν : IsCriticalSpinState ν) (hf : IsFreeBoundaryState (criticalBeta 1) ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hF : IsLatticeField (varianceUnit ν hp.twoPoint_nonneg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hm : RepresentsMoments μ M) (hj : JointConvergence ν a M jointFilter)
    (hne : μ.toMeasure ≠ Measure.dirac 0) :
    ∃ W : JointDistribution 2 (Fin 1), IsSpinLimit ν F a μ M W ∧ HasNonzeroTwoPoint (N := 1) W := by
  obtain ⟨R,hR⟩ := OneComponent.scalar_reconstruction hf hF ha hl.1 hne
  obtain ⟨_,E,⟨T,hT,hi,hS,_⟩,hw,hg,hu,h₁,h₂⟩ := hR.reconstruction
  have hr := reflection hν
  have hzero (l : Fin 1 → Fin (1 : ℕ+)) : W R 1 l = 0 := by
    ext f
    exact congrFun h₁ f
  refine ⟨W R,⟨ha,hl,hν.nondegenerate_of_reflection hr hF ha hl,hm,
    os hj hr hp he ha hm hT hi,wick ?_ hw hu,multiplet R hg,fun i => hzero (fun _ => i)⟩,?_⟩
  · intro n l f
    rw [identify hm hT]
    exact hS n f
  · intro i h
    apply h₂
    funext f
    exact DFunLike.congr_fun h f

/-- Every prescribed vanishing mesh has an extracted limit with the scalar
two-point witness. The unit and the lattice maps precede the mesh. -/
theorem arbitrary_mesh :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 1)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration 1 → Field 1),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 1) (M : MomentFamily 1) (W : JointDistribution 2 (Fin 1)),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ M W ∧ HasNonzeroTwoPoint (N := 1) W := by
  obtain ⟨ν,hp,F,hν,he,_,_,hF,hall,_⟩ := OneComponent.exists_joint_subseq
  obtain ⟨ν₀,hν₀,hf,_⟩ := OneComponent.exists_state
  have hfree : IsFreeBoundaryState (criticalBeta 1) ν :=
    (show ν₀ = ν from critical_gibbs_unique hν₀.gibbs hν.gibbs) ▸ hf
  refine ⟨ν,varianceUnit ν hp.twoPoint_nonneg,F,hν,hF,fun a ha => ?_⟩
  obtain ⟨k,μ,M,hk,hv,hl,hm,hj,_,_,_,hne⟩ := hall a ha
  obtain ⟨U,hU⟩ := limit hν hfree hp he hF hv hl hm hj hne
  exact ⟨k,μ,M,U,hk,hU⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar
end

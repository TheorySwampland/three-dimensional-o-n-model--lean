module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GaussianLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallEndpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Reflection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.LengthReduction

/-! Every stationary state at the maximal magnetization length admits
the common Gaussian scaling limit. This uses the supporting-face
argument of continuity/periodic.md, not exhaustion by the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}
    (hβ : 0 < β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : ‖magnetization ν‖ = spontaneousMagnetization N β)

include hβ ht hg hm

theorem reflectionPositive_of_maximal : IsReflectionPositiveState ν.toMeasure := by
  by_cases h₁ : N.val = 1
  · have hn : N = 1 := PNat.eq h₁
    subst N
    exact reflectionPositive_one_of_maximal hβ.le ht hg hm
  by_cases h₂ : N.val = 2
  · have hn : N = 2 := PNat.eq h₂
    subst N
    exact reflectionPositive_two hβ (ergodic_of_pure ht (maximal_phase hβ ht hg hm).1)
  have hn : 1 ≤ N.val := N.property
  have hN : 3 ≤ N.val := by omega
  let i : Fin N := ⟨0,N.property⟩
  let w : SpinSpace N := spontaneousMagnetization N β • EuclideanSpace.single i 1
  have hw : ‖magnetization ν‖ = ‖w‖ := by
    simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single,hm,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]
  let U := (ℝ ∙ (magnetization ν - w))ᗮ.reflection
  have hu : U (magnetization ν) = w := Submodule.reflection_sub hw
  have ha : Face.IsMaximal β i (rotateLaw U ν) :=
    .of_mean (stationary_rotate U ht) (gibbs_rotate U hg)
      ((magnetization_rotate U ν).trans hu)
  simpa only [rotateLaw_symm] using
    reflectionPositive_rotateLaw U.symm (ha.reflectionPositive hN hβ)

theorem exists_gaussian_limit_of_maximal :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N),
      CommonAmplitude ν A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ :=
  exists_gaussian_limit (ergodic_of_pure ht (maximal_phase hβ ht hg hm).1) hβ
    (reflectionPositive_of_maximal hβ ht hg hm)

theorem exists_axialAmplitude_of_maximal (hN : 2 ≤ N.val)
    (hmag : magnetization ν = m • e.val) :
    ∃ α ℓ : ℝ, β * α ∈ Set.Icc (m^2) 1 ∧ β * ℓ ∈ Set.Icc 0 1 ∧ AxialAmplitude ν e α ℓ := by
  refine exists_axialAmplitude hN (ergodic_of_pure ht (maximal_phase hβ ht hg hm).1)
    hβ hmag (reflectionPositive_of_maximal hβ ht hg hm) ?_
  intro U hU
  apply stabilizer_of_maximal hβ ht hg hm
  rw [hmag,map_smul,hU]

theorem goldstone_iff_longitudinal_of_maximal (hN : 2 ≤ N.val) (hp : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    (∃ (a : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < a ∧ m^2 ≤ β*a ∧ β*a ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e a μ) ↔
      LongitudinalZero ν e := by
  obtain ⟨α,ℓ,_,_,ha⟩ := exists_axialAmplitude_of_maximal hβ ht hg hm hN hmag
  exact ha.goldstone_iff_longitudinal (ergodic_of_pure ht (maximal_phase hβ ht hg hm).1)
    hβ (reflectionPositive_of_maximal hβ ht hg hm) hp hmag

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

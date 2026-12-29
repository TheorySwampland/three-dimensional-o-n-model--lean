module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Wedge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Spectrum
public import UniqueCFT.Conformal.Modular.Bisognano.Continuation

/-! Continue a wedge word with an arbitrary list of component labels.
The compact frequency packets depend only on the real test functions,
and the spectral congruence uses the joint multiplet Gram form. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open MeasureTheory OSReconstruction Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.GNS UniqueCFT.Modular UniqueCFT.Modular.Bisognano
open UniqueCFT.Diamond (boostTest)
open UniqueCFT.GNS.Spectrum (reflectionTest)
open scoped Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} {l : Fin n → Fin 2} {W : JointDistribution 2 (Fin 2)}

theorem joint_congr (hW : IsWightmanMultiplet W) {A : Test 2 n →L[ℂ] E}
    (hA : ∀ f g, ⟪A f,A g⟫_ℂ = blockPair W l l f g) (φ ψ : Test 2 n)
    (he : ∀ p : Config 2 n, (∀ i, tailMomentum p i ∈ Minkowski.closedFutureCone 2) →
      (∫ x, φ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
      ∫ x, ψ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) :
    A φ = A ψ := by
  apply ext_inner_left ℂ
  intro x
  rw [← sub_eq_zero,← inner_sub_right,← map_sub]
  have hs : osiiCanonicalFrequencyDistribution (d := 2) ((innerSL ℂ x).comp A)
      (physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) (φ-ψ))) = 0 := by
    apply Projection.Reeh.spectrum hW hA
    intro p hp hcone
    apply hp
    change physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) (φ-ψ)) p = 0
    rw [map_sub,map_sub,sub_apply,physicsFourier_integral,physicsFourier_integral,sub_eq_zero]
    exact he _ (tailMomentum_dual hcone)
  rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM] at hs
  have hflat : OSReconstruction.unflattenSchwartzNPoint (d := 2)
      (OSReconstruction.flattenSchwartzNPoint (d := 2) (φ-ψ)) = φ-ψ := by
    ext y
    simp only [OSReconstruction.unflattenSchwartzNPoint_apply,
      OSReconstruction.flattenSchwartzNPoint_apply,ContinuousLinearEquiv.symm_apply_apply]
  change ⟪x,A (OSReconstruction.unflattenSchwartzNPoint (d := 2)
    (OSReconstruction.flattenSchwartzNPoint (d := 2) (φ-ψ)))⟫_ℂ = 0 at hs
  rwa [hflat] at hs

variable [CompleteSpace E] {J : JointField 2 E (Fin 2)}

theorem continue_word (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i)
    (hw : J.Represents W) (hW : IsWightmanMultiplet W)
    (l : Fin n → Fin 2) (u : WedgeWord n) :
    ∃ F : ℂ → E, DifferentiableOn ℂ F Borchers.interior ∧ ContinuousOn F Borchers.strip ∧
      (∀ t : ℝ, F t = J.wordVector l (fun i => JointField.complexify (boostTest 0 t (u.f i)))) ∧
      ∀ t : ℝ, F (t + π * Complex.I) = J.wordVector l
        (fun i => JointField.complexify (reflectionTest (boostTest 0 t (u.f i)))) := by
  obtain ⟨A,hf,hA⟩ := Projection.Reeh.joint l hr ha hw
  let F (z : ℂ) := A (physicalTest n ((frequency_rapid u).test z))
  refine ⟨F, (frequency_rapid u).diff (A.comp (physicalTest n)) Borchers.interior_open
    (Borchers.interior_le.trans Borchers.punctured_le),
    (frequency_rapid u).cont (A.comp (physicalTest n))
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)), ?_, ?_⟩
  · intro t
    refine (joint_congr hW hA _ (wordTest (boostTest 0 t ∘ u.f)) ?_).trans (hf _)
    intro p hp
    exact (physical_kernel u (Inclusion.base_point t) p hp).trans (kernel_lower u t p).symm
  · intro t
    refine (joint_congr hW hA _ (wordTest (reflectionTest ∘ boostTest 0 t ∘ u.f)) ?_).trans (hf _)
    intro p hp
    exact (physical_kernel u (Inclusion.top_point t) p hp).trans (kernel_upper u t p).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

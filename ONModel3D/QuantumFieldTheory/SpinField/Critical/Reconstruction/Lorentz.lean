module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.WickEntry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVINativeCovariance
import OSReconstruction.Adapter.Wightman
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanTubeIdentity
import NonzeroQFT.AngularVolume
import IsingI.Boundary
import IsingI.OrderedTests

/-! The internal word does not change in a spacetime rotation. Pulling
back compact tests on the intersection of two Wick sections gives
exactly the distributional input for the existing complex Lorentz
invariance theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.Foundation.Tube QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationConfigEquiv
  measurePreserving_rotationConfigEquiv)

variable {N : ℕ+} {n : ℕ} {M : MomentFamily N} {W : JointDistribution 2 (Fin N)}

theorem complex_lorentz_of_ordered_section (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (F : ComplexConfig 2 n → ℂ)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (he : ∀ f : Test 2 n, HasCompactSupport ⇑f →
      tsupport ⇑f ⊆ orderedPositiveTimeRegion 2 n →
      M n l f = ∫ x, F (wickRotate x) * f x)
    (Λ : ComplexLorentzGroup 2) (z : ComplexConfig 2 n)
    (hz : z ∈ _root_.ForwardTube 2 n)
    (hΛz : BHW.complexLorentzAction Λ z ∈ _root_.ForwardTube 2 n) :
    F (BHW.complexLorentzAction Λ z) = F z := by
  rw [tube_eq,← BHW_forwardTube_eq] at hF
  rw [← BHW_forwardTube_eq] at hz hΛz
  refine BHW.Task5Bridge.complex_lorentz_invariance_from_euclidean_distributional n F hF ?_
    Λ z hz hΛz
  intro Q hdet hQ f hc hs
  simp only [BHW_forwardTube_eq,← osiiWickRotateConfig_ofEuclidean Q hdet hQ] at hs ⊢
  let e : Config 2 n ≃L[ℝ] Config 2 n := rotationConfigEquiv Q hQ
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  have hg (x : Config 2 n) : g (e x) = f x := by
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  have hsf : tsupport ⇑f ⊆ orderedPositiveTimeRegion 2 n :=
    fun _ hx => mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube (hs hx).1
  have hsg : tsupport ⇑g ⊆ orderedPositiveTimeRegion 2 n := by
    intro y hy
    have hpre : e.symm y ∈ tsupport ⇑f :=
      tsupport_comp_subset_preimage ⇑f e.symm.continuous hy
    have hh := (hs hpre).2
    change (fun j => wickRotatePoint (e (e.symm y) j)) ∈ _root_.ForwardTube 2 n at hh
    rw [e.apply_symm_apply] at hh
    exact mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube hh
  have hm : M n l f = M n l g := by
    apply hos.euclidean n l Q 0 hQ
    intro x
    simpa only [add_zero,e,
      ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationConfigEquiv_apply] using (hg x).symm
  have hf' := he f hc hsf
  have hg' := he g (hc.comp_homeomorph e.symm.toHomeomorph) hsg
  have hp := (measurePreserving_rotationConfigEquiv (n := n) Q hQ).integral_comp'
    (f := e.toHomeomorph.toMeasurableEquiv) (fun y => F (wickRotate y) * g y)
  change (∫ x, F (wickRotate (e x)) * g (e x)) = _ at hp
  simp_rw [hg] at hp
  exact hp.trans (hg'.symm.trans (hm.symm.trans hf'))

theorem complex_lorentz_of_section (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (F : ComplexConfig 2 n → ℂ)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (he : ∀ f : ZeroTest 2 n, M n l f.val = ∫ x, F (wickRotate x) * f.val x)
    (Λ : ComplexLorentzGroup 2) (z : ComplexConfig 2 n)
    (hz : z ∈ _root_.ForwardTube 2 n)
    (hΛz : BHW.complexLorentzAction Λ z ∈ _root_.ForwardTube 2 n) :
    F (BHW.complexLorentzAction Λ z) = F z :=
  complex_lorentz_of_ordered_section hos l F hF
    (fun f _ hs => he ⟨f,IsingI.vanishesOnDiagonal_of_ordered hs⟩) Λ z hz hΛz

theorem wick_lorentz (hos : IsOSMultiplet M) (hw : IsJointWickPair M W)
    (n : ℕ) (l : Fin n → Fin N) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous (d := 2) L) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => (metricAdjoint (d := 2) L).mulVec (x i))) :
    W n l g = W n l f := by
  obtain ⟨F,hF,hb,he⟩ := wickEntry hw n l
  rw [HasBoundaryValue,direction_eq] at hb
  let Λ : LorentzGroup 2 := ⟨L,hL.1.1,hL.1.2,hL.2⟩
  symm
  refine bv_lorentz_covariance_transfer_orthochronous_of_tube_covariance n
    (W n l) F hb ?_ Λ (LorentzGroup.zero_zero_ge_one Λ) f g hfg
  intro A hA x ε hε
  let y := canonicalForwardConeDirection (d := 2) n
  have hy : ForwardDirection y := by
    rw [direction_eq]
    exact canonicalForwardConeDirection_mem n
  have hz := IsingI.approach_mem_forwardTube hy hε x
  rw [tube_eq] at hz
  exact complex_lorentz_of_section hos l F hF he
    (ComplexLorentzGroup.ofReal (wightmanToLorentzGroup A)) _ hz
    (orthochronous_preserves_forward_tube A hA _ hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end

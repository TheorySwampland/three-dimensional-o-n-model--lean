module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Lorentz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedExtendedTube

/-! Descend the Lorentz action to the physical kernel in difference
coordinates. A real Lorentz transformation carries a safe representative
to the absolute forward tube, where ordered recovery already determines
the function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N}

theorem OrderedRecovery.real_lorentz (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (k : ℕ) (l : Fin (k+1) → Fin N) (L : LorentzLieGroup.RestrictedLorentzGroup 2)
    (z : ComplexConfig 2 k) (hz : z ∈ TubeDomainSetPi (BHW.ProductForwardConeReal 2 k)) :
    (D.data k l).kernel (BHW.complexLorentzAction (ComplexLorentzGroup.ofReal L) z) =
      (D.data k l).kernel z := by
  have hsafe := BHW.safeSection_mem_forwardTube k z
    ((BHW.mem_productForwardCone_iff_im_mem_real k 2 z).mpr hz)
  have hL := BHW.ofReal_preserves_forwardTube L _ hsafe
  rw [BHW_forwardTube_eq] at hsafe hL
  have ha := complex_lorentz_of_ordered_section hos l _ (D.holomorphic _ _) (he k l)
    (ComplexLorentzGroup.ofReal L) _ hsafe hL
  rw [kernel,(D.data k l).wickPairKernel_eqOn_forwardTube hL,
    (D.data k l).wickPairKernel_eqOn_forwardTube hsafe] at ha
  simpa only [BHW.reducedDiffMap_action,BHW.reducedDiffMap_safeSection] using ha

def OrderedRecovery.preInput (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (k : ℕ) (l : Fin (k+1) → Fin N) : BHW.ReducedForwardTubePreInput 2 k where
  toFun := (D.data k l).kernel
  holomorphic := (D.data k l).holomorphic.mono fun z hz =>
    (BHW.mem_productForwardCone_iff_im_mem_real k 2 z).mp hz
  real_lorentz_invariant := fun L z hz _ =>
    he.real_lorentz hos k l (wightmanToLorentzGroup L) z
      ((BHW.mem_productForwardCone_iff_im_mem_real k 2 z).mp hz)

theorem OrderedRecovery.complex_lorentz (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (k : ℕ) (l : Fin (k+1) → Fin N) (L : ComplexLorentzGroup 2) (z : ComplexConfig 2 k)
    (hz : z ∈ TubeDomainSetPi (BHW.ProductForwardConeReal 2 k))
    (hLz : BHW.complexLorentzAction L z ∈ TubeDomainSetPi (BHW.ProductForwardConeReal 2 k)) :
    (D.data k l).kernel (BHW.complexLorentzAction L z) = (D.data k l).kernel z :=
  (he.preInput hos k l).complex_lorentz_invariant L z
    ((BHW.mem_productForwardCone_iff_im_mem_real k 2 z).mpr hz)
    ((BHW.mem_productForwardCone_iff_im_mem_real k 2 _).mpr hLz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end

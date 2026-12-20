module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SourceOrder

/-! Equality of the regulated source pairings for arbitrary component
lists. On the support of the reflected product the lift lies in the
physical forward tube. A uniform complex translation does not affect
its differences. The only permutation is the left reversal, handled
together with its labels by the ordered chart identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

theorem OrderedRecovery.lifted (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (b : Fin (m+1) → Fin N)
    (f : euclideanPositiveTimeSubmodule (d := 2) n)
    (g : euclideanPositiveTimeSubmodule (d := 2) (m+1))
    (hf : HasCompactSupport ⇑f.val) (hg : HasCompactSupport ⇑g.val)
    (t : ℝ) (ht : 0 < t) :
    (∫ x : Config 2 (n+(m+1)),
      D.kernel (n+(m+1)) (Fin.append (l ∘ Fin.rev) b)
        (section43OSForwardTubeLift_succRight 2 t x) *
        f.val.osConjTensorProduct g.val x) =
      M (n+(m+1)) (Fin.append l b)
        (f.val.osConjTensorProduct (timeShiftSchwartzNPoint t g.val)) := by
  let c := Fin.append (l ∘ Fin.rev) b
  let σ := section43LeftBlockReversePerm_succRight n m
  let H := D.data (n+m) c
  let A (z : ComplexConfig 2 (n+(m+1))) := H.kernel (BHW.reducedDiffMap (n+(m+1)) 2 (z ∘ σ))
  let g' : euclideanPositiveTimeSubmodule (d := 2) (m+1) :=
    ⟨timeShiftSchwartzNPoint t g.val,
      timeShiftSchwartzNPoint_preserves_ordered_positive_tsupport t ht g.val g.property⟩
  have hgc : HasCompactSupport ⇑g'.val := by
    have hgt : g'.val = translateSchwartzNPoint (timeShiftVec 2 t) g.val := by
      ext x
      exact (timeShiftSchwartzNPoint_apply t g.val x).trans
        (translateSchwartzNPoint_apply _ _ _).symm
    rw [hgt]
    exact translateSchwartzNPoint_hasCompactSupport _ _ hg
  refine Eq.trans ?_ (he.reflected hos l b f g' hf hgc)
  refine Eq.trans ?_ (simpleTensor_timeShift_integral_eq_xiShift (Nat.succ_pos m)
    f.val g.val t A).symm
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.val.osConjTensorProduct g.val x = 0
  · simp only [hx,mul_zero]
  have hz : section43OSForwardTubeLift_succRight 2 t x ∈ _root_.ForwardTube 2 (n+(m+1)) := by
    rw [forwardTube_eq_imPreimage]
    exact section43OSForwardTubeLift_mem_forwardTube_of_osSupport_succRight 2 f g ht hx
  apply congrArg (fun z => z * f.val.osConjTensorProduct g.val x)
  refine (H.wickPairKernel_eqOn_forwardTube hz).trans ?_
  exact congrArg H.kernel (BHW.reducedDiffMap_translate_uniform_eq (n+(m+1)) 2
    (section43OSBorchersTimeShiftConfig_succRight 2 t x)
    (section43OSForwardTubeLiftTranslation_succRight 2 t x))

theorem OrderedRecovery.regulated (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (b : Fin (m+1) → Fin N)
    (φ : Test 2 n) (ψ : Test 2 (m+1))
    (f : euclideanPositiveTimeSubmodule (d := 2) n)
    (g : euclideanPositiveTimeSubmodule (d := 2) (m+1))
    (hf : HasCompactSupport ⇑f.val) (hg : HasCompactSupport ⇑g.val)
    (hφ : section43FourierLaplaceRepresentative 2 n f (section43FrequencyRepresentative 2 n φ))
    (hψ : section43FourierLaplaceRepresentative 2 (m+1) g
      (section43FrequencyRepresentative 2 (m+1) ψ))
    (t : ℝ) (ht : 0 < t) :
    (D (n+m) (Fin.append (m := n) (n := m+1) (l ∘ Fin.rev) b)).toSpectralData.fullFrequencyDistribution
      (section43OS24Kernel_succRight 2 n m φ ψ t ht) =
      M (n+(m+1)) (Fin.append l b)
        (f.val.osConjTensorProduct (timeShiftSchwartzNPoint t g.val)) := by
  let c := Fin.append (l ∘ Fin.rev) b
  let P := (D (n+m) c).toSpectralData
  have hk : (D.data (n+m) c).kernel = P.kernel :=
    OSIIReducedForwardTubeBoundaryData.congrBoundary_kernel _ _
  obtain ⟨ho,hv,hc,hs⟩ := fullForwardFlatCone_geometry 2 (n+(m+1))
  refine (section43OS24Kernel_pairing_eq_forwardTubeLiftIntegral_succRight_of_FL
    2 n m (D.kernel (n+(m+1)) c) ho hv hc hs P.fullFrequencyDistribution ?_
    φ ψ f g hf hg hφ hψ ht P.fullFrequencyDistribution_support).trans
      (he.lifted hos l b f g hf hg t ht)
  intro z hz
  have hz' : z ∈ _root_.ForwardTube 2 (n+(m+1)) := by
    rw [forwardTube_eq_imPreimage]
    exact hz
  refine ((D.data (n+m) c).wickPairKernel_eqOn_forwardTube hz').trans ?_
  exact (congrFun hk _).trans (P.fullFrequencyDistribution_fourierLaplace ho hv hc hs z hz).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end

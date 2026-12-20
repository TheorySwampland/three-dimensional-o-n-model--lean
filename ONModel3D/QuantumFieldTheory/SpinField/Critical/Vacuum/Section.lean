module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Gap

/-! Labelled adaptation of OSReconstruction, Chapter VI
ForwardTubeEuclideanDensity (ModularPhysics contributors, Apache-2.0).
The Wick restriction of the same analytic continuation agrees with
each ordered chart away from the coincidence locus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

def realSection (D : Reduced N) (l : Fin (k+1) → Fin N) (x : Config 2 (k+1)) :=
  analyticKernel D l (wickRotate x)

theorem realSection_glued (D : Reduced N) (l : Fin (k+1) → Fin N) (x : Config 2 (k+1)) :
    realSection D l x = gluedKernel D l (SCV.realToComplexProduct x) := by
  change analyticKernel D l (fun i => wickRotatePoint (x i)) = _
  rw [analyticKernel]
  congr 1
  funext i μ
  simp only [osiiAxisPairWickBlockCLE_symm_apply,
    osiiAxisPairInverseWickBlock_wickRotatePoint,SCV.realToComplexProduct]

theorem Coherent.realSection_eqOn (h : Coherent D) (l : Fin (k+1) → Fin N)
    (i : OSIIEuclideanOrderIndex 2 k) :
    Set.EqOn (realSection D l) (orderedChart D l i) (osiiEuclideanOrderRegion i) := by
  intro x hx
  rw [realSection_glued,h.glued_eqOn l i
    ((osiiEuclideanOrderComplexRegion_realToComplex_iff i x).mpr hx),complexChart_real]

theorem realSection_zero (D : Reduced N) (l : Fin (k+1) → Fin N)
    {x : Config 2 (k+1)} (hx : x ∈ CoincidenceLocus 2 (k+1)) : realSection D l x = 0 := by
  rw [realSection_glued]
  exact glued_zero D l fun hy => ((osiiEuclideanComplexDomain_realToComplex_iff x).mp hy) hx

theorem Coherent.realSection_continuous (h : Coherent D) (l : Fin (k+1) → Fin N) :
    ContinuousOn (realSection D l) (CoincidenceLocus 2 (k+1))ᶜ := by
  intro x hx
  rw [← iUnion_osiiEuclideanOrderRegion] at hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  have hU := (isOpen_osiiEuclideanOrderRegion i).mem_nhds hi
  have he : realSection D l =ᶠ[𝓝 x] orderedChart D l i := by
    filter_upwards [hU] with y hy
    exact h.realSection_eqOn l i hy
  exact (((orderedChart_continuousOn D l i x hi).continuousAt hU).congr_of_eventuallyEq he
    ).continuousWithinAt

theorem Coherent.realSection_measurable (h : Coherent D) (l : Fin (k+1) → Fin N) :
    Measurable (realSection D l) := by
  classical
  have hm := (h.realSection_continuous l).measurable_piecewise (g := fun _ => (0 : ℂ))
    continuousOn_const isClosed_CoincidenceLocus.measurableSet.compl
  have he : (CoincidenceLocus 2 (k+1))ᶜ.piecewise (realSection D l) (fun _ => 0) =
      realSection D l := by
    funext x
    by_cases hx : x ∈ CoincidenceLocus 2 (k+1)
    · simp [Set.piecewise,hx,realSection_zero D l hx]
    · simp [Set.piecewise,hx]
  rwa [he] at hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end

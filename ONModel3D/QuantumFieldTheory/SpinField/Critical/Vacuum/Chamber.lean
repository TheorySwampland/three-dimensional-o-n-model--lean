module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ReducedKernel
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIEuclideanHolomorphicGluing

/-! Labelled adaptation of OSReconstruction, Chapter VI
ForwardTubeChronologicalRecovery and EuclideanHolomorphicGluing
(ModularPhysics contributors, Apache-2.0). Each ordering transports
its internal labels together with the Euclidean variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

def orderedChart (D : Reduced N) (l : Fin (k+1) → Fin N) (i : OSIIEuclideanOrderIndex 2 k) :=
  (D.data k (l ∘ i.2)).euclideanOrderKernel i

theorem orderedChart_continuousOn (D : Reduced N) (l : Fin (k+1) → Fin N)
    (i : OSIIEuclideanOrderIndex 2 k) :
    ContinuousOn (orderedChart D l i) (osiiEuclideanOrderRegion i) :=
  (D.data k (l ∘ i.2)).holomorphic.continuousOn.comp
    (continuous_osiiReducedWickRotateConfig.comp
      ((BHW.reducedDiffMapRealCLM (k+1) 2).continuous.comp
        (continuous_osiiEuclideanOrderAction i))).continuousOn
    (fun _ hx => osiiReducedWickRotateConfig_mem_productForwardTube_of_strictPositive _ hx)

def Coherent (D : Reduced N) : Prop :=
  ∀ (k : ℕ) (l : Fin (k+1) → Fin N) (i j : OSIIEuclideanOrderIndex 2 k),
    Set.EqOn (orderedChart D l i) (orderedChart D l j)
      (osiiEuclideanOrderRegion i ∩ osiiEuclideanOrderRegion j)

/-- Comparison through the same Euclidean moment, with no permutation
invariance imposed on a single labelled boundary distribution. -/
theorem coherent_of_chambers {M : MomentFamily N}
    (h : ∀ (k : ℕ) (l : Fin (k+1) → Fin N) (i : OSIIEuclideanOrderIndex 2 k)
      (f : Test 2 (k+1)), HasCompactSupport ⇑f →
      (∀ x ∈ tsupport ⇑f, x ∈ osiiEuclideanOrderRegion i) →
      (∫ x, orderedChart D l i x * f x) = M (k+1) l f) : Coherent D := by
  intro k l i j
  apply SCV.eqOn_open_of_compactSupport_schwartz_integral_eq_of_continuousOn
    ((isOpen_osiiEuclideanOrderRegion i).inter (isOpen_osiiEuclideanOrderRegion j))
    ((orderedChart_continuousOn D l i).mono Set.inter_subset_left)
    ((orderedChart_continuousOn D l j).mono Set.inter_subset_right)
  intro f hc hs
  exact (h k l i f hc fun _ hx => (hs hx).1).trans
    (h k l j f hc fun _ hx => (hs hx).2).symm

def complexChart (D : Reduced N) (l : Fin (k+1) → Fin N) (i : OSIIEuclideanOrderIndex 2 k) :=
  (D.data k (l ∘ i.2)).euclideanComplexChartKernel i

theorem complexChart_real (D : Reduced N) (l : Fin (k+1) → Fin N)
    (i : OSIIEuclideanOrderIndex 2 k) (x : Config 2 (k+1)) :
    complexChart D l i (SCV.realToComplexProduct x) = orderedChart D l i x :=
  (D.data k (l ∘ i.2)).euclideanComplexChartKernel_realToComplex i x

theorem complexChart_holomorphic (D : Reduced N) (l : Fin (k+1) → Fin N)
    (i : OSIIEuclideanOrderIndex 2 k) :
    DifferentiableOn ℂ (complexChart D l i) (osiiEuclideanOrderComplexRegion i) :=
  (D.data k (l ∘ i.2)).euclideanComplexChartKernel_holomorphic i

theorem Coherent.complex (h : Coherent D) (l : Fin (k+1) → Fin N)
    (i j : OSIIEuclideanOrderIndex 2 k) :
    Set.EqOn (complexChart D l i) (complexChart D l j)
      (osiiEuclideanOrderComplexRegion i ∩ osiiEuclideanOrderComplexRegion j) := by
  intro z hz
  apply SCV.holomorphic_eq_of_eq_on_real_of_connected_finite_product
    ((isOpen_osiiEuclideanOrderComplexRegion i).inter (isOpen_osiiEuclideanOrderComplexRegion j))
    ⟨⟨z,hz⟩,((convex_osiiEuclideanOrderComplexRegion i).inter
      (convex_osiiEuclideanOrderComplexRegion j)).isPreconnected⟩
    ((complexChart_holomorphic D l i).mono Set.inter_subset_left)
    ((complexChart_holomorphic D l j).mono Set.inter_subset_right)
    (x₀ := fun a μ => (z a μ).re)
    ⟨osiiEuclideanOrderComplexRegion_realPart_mem i hz.1,
      osiiEuclideanOrderComplexRegion_realPart_mem j hz.2⟩ ?_ z hz
  intro x hx
  change complexChart D l i (SCV.realToComplexProduct x) =
    complexChart D l j (SCV.realToComplexProduct x)
  rw [complexChart_real,complexChart_real]
  exact h k l i j ⟨(osiiEuclideanOrderComplexRegion_realToComplex_iff i x).mp hx.1,
    (osiiEuclideanOrderComplexRegion_realToComplex_iff j x).mp hx.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end

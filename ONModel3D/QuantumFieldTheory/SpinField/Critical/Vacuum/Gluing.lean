module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Chamber

/-! Adapted from OSReconstruction, Chapter VI EuclideanHolomorphicGluing
(ModularPhysics contributors, Apache-2.0). On the glued domain the
permutation law moves labels and spacetime slots simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

def gluedKernel (D : Reduced N) (l : Fin (k+1) → Fin N) : ComplexConfig 2 (k+1) → ℂ :=
  SCV.glued_iUnion osiiEuclideanOrderComplexRegion (complexChart D l)

theorem Coherent.glued_eqOn (h : Coherent D) (l : Fin (k+1) → Fin N)
    (i : OSIIEuclideanOrderIndex 2 k) :
    Set.EqOn (gluedKernel D l) (complexChart D l i) (osiiEuclideanOrderComplexRegion i) :=
  SCV.glued_iUnion_eqOn (h.complex l) i

theorem Coherent.glued_holomorphic (h : Coherent D) (l : Fin (k+1) → Fin N) :
    DifferentiableOn ℂ (gluedKernel D l) (osiiEuclideanComplexDomain 2 k) :=
  SCV.differentiableOn_glued_iUnion (Set.Subset.refl _) isOpen_osiiEuclideanOrderComplexRegion
    (complexChart_holomorphic D l) (h.complex l)

theorem glued_zero (D : Reduced N) (l : Fin (k+1) → Fin N)
    {z : ComplexConfig 2 (k+1)} (hz : z ∉ osiiEuclideanComplexDomain 2 k) :
    gluedKernel D l z = 0 := by
  have hnone : ¬ ∃ i : OSIIEuclideanOrderIndex 2 k, z ∈ osiiEuclideanOrderComplexRegion i :=
    fun h => hz (Set.mem_iUnion.mpr h)
  simp [gluedKernel,SCV.glued_iUnion,hnone]

theorem Coherent.glued_perm (h : Coherent D) (l : Fin (k+1) → Fin N)
    (σ : Equiv.Perm (Fin (k+1))) (z : ComplexConfig 2 (k+1)) :
    gluedKernel D (l ∘ σ) (fun j => z (σ j)) = gluedKernel D l z := by
  by_cases hz : z ∈ osiiEuclideanComplexDomain 2 k
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ((osiiEuclideanComplexDomain_perm_iff σ z).mpr hz)
    have hj : z ∈ osiiEuclideanOrderComplexRegion (i.1,i.2.trans σ) := by
      change osiiEuclideanOrderComplexTubeMap (i.1,i.2.trans σ) z ∈
        TubeDomainSetPi (BHW.ProductForwardConeReal 2 k)
      rw [← osiiEuclideanOrderComplexTubeMap_perm]
      exact hi
    rw [h.glued_eqOn _ i hi,h.glued_eqOn l (i.1,i.2.trans σ) hj]
    exact congrArg (D.data k ((l ∘ σ) ∘ i.2)).kernel
      (osiiEuclideanOrderComplexTubeMap_perm i σ z)
  · rw [glued_zero D l hz]
    exact glued_zero _ _ (fun hz' => hz ((osiiEuclideanComplexDomain_perm_iff σ z).mp hz'))

theorem Coherent.glued_translate (h : Coherent D) (l : Fin (k+1) → Fin N)
    (z : ComplexConfig 2 (k+1)) (a : Fin 3 → ℂ) :
    gluedKernel D l (fun j => z j + a) = gluedKernel D l z := by
  by_cases hz : z ∈ osiiEuclideanComplexDomain 2 k
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    have hia := (osiiEuclideanOrderComplexRegion_translate_iff i z a).mpr hi
    rw [h.glued_eqOn l i hia,h.glued_eqOn l i hi]
    exact congrArg (D.data k (l ∘ i.2)).kernel (osiiEuclideanOrderComplexTubeMap_translate i z a)
  · rw [glued_zero D l hz]
    refine glued_zero D l ?_
    intro ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    exact hz (Set.mem_iUnion.mpr ⟨i,(osiiEuclideanOrderComplexRegion_translate_iff i z a).mp hi⟩)

def analyticKernel (D : Reduced N) (l : Fin (k+1) → Fin N) (z : ComplexConfig 2 (k+1)) :=
  gluedKernel D l (fun j => (osiiAxisPairWickBlockCLE (d := 2)).symm (z j))

theorem Coherent.analytic_holomorphic (h : Coherent D) (l : Fin (k+1) → Fin N) :
    DifferentiableOn ℂ (analyticKernel D l) (osiiEuclideanHolomorphicDomain 2 k) := by
  have hi : Differentiable ℂ (fun z : ComplexConfig 2 (k+1) =>
      fun j => (osiiAxisPairWickBlockCLE (d := 2)).symm (z j)) := by
    apply differentiable_pi.mpr
    intro j
    exact osiiAxisPairWickBlockCLE.symm.differentiable.comp (differentiable_apply j)
  exact (h.glued_holomorphic l).comp hi.differentiableOn (Set.mapsTo_preimage _ _)

theorem Coherent.analytic_eq_of_reduced_mem (h : Coherent D) (l : Fin (k+1) → Fin N)
    {z : ComplexConfig 2 (k+1)}
    (hz : BHW.reducedDiffMap (k+1) 2 z ∈ TubeDomainSetPi (BHW.ProductForwardConeReal 2 k)) :
    analyticKernel D l z = (D.data k l).kernel (BHW.reducedDiffMap (k+1) 2 z) := by
  have hi : (fun j => (osiiAxisPairWickBlockCLE (d := 2)).symm (z j)) ∈
      osiiEuclideanOrderComplexRegion (osiiIdentityEuclideanOrderIndex 2 k) := by
    change osiiEuclideanOrderComplexTubeMap (osiiIdentityEuclideanOrderIndex 2 k) _ ∈
      TubeDomainSetPi (BHW.ProductForwardConeReal 2 k)
    rwa [osiiEuclideanOrderComplexTubeMap_identity_inverseWick]
  rw [analyticKernel,h.glued_eqOn l _ hi]
  exact congrArg (D.data k l).kernel (osiiEuclideanOrderComplexTubeMap_identity_inverseWick z)

theorem Coherent.analytic_perm (h : Coherent D) (l : Fin (k+1) → Fin N)
    (σ : Equiv.Perm (Fin (k+1))) (z : ComplexConfig 2 (k+1)) :
    analyticKernel D (l ∘ σ) (fun j => z (σ j)) = analyticKernel D l z :=
  h.glued_perm l σ (fun j => (osiiAxisPairWickBlockCLE (d := 2)).symm (z j))

theorem Coherent.analytic_translate (h : Coherent D) (l : Fin (k+1) → Fin N)
    (z : ComplexConfig 2 (k+1)) (a : Fin 3 → ℂ) :
    analyticKernel D l (fun j => z j + a) = analyticKernel D l z := by
  simpa only [analyticKernel,map_add] using h.glued_translate l
    (fun j => (osiiAxisPairWickBlockCLE (d := 2)).symm (z j))
    ((osiiAxisPairWickBlockCLE (d := 2)).symm a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end

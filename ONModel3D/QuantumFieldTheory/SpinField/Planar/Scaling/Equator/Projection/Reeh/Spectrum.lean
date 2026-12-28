module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Density
public import UniqueCFT.Field.Ordered.TailMomentum
public import UniqueCFT.Field.Ordered.WedgeUniqueness
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SourcePairing
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Reduced
import OSReconstruction.Wightman.Reconstruction.WickRotation.RToEForwardTube

/-!
# Joint spectral support for a mixed component word

A diagonal Gram entry uses the physical doubled word with its left
block reversed. Every right tail lies in the future cone, so the
smeared vector itself has positive energy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh

open Critical Critical.Vacuum QFTInfra.Foundation QFTInfra.WightmanAxiom
open OSReconstruction UniqueCFT.GNS Metric Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : JointDistribution 2 (Fin 2)} {n : ℕ} {l : Fin n → Fin 2}
    {A : Test 2 n →L[ℂ] E} (hW : IsWightmanMultiplet W)
    (hA : ∀ f g, ⟪A f, A g⟫_ℂ = blockPair W l l f g)

include hW hA

theorem spectrum (x : E) : HasFourierSupportInDualCone (ForwardConeFlat 2 n)
    (osiiCanonicalFrequencyDistribution (d := 2) ((innerSL ℂ x).comp A)) := by
  intro ψ hψ
  cases n with
  | zero =>
    have h : ψ = 0 := by
      refine SchwartzMap.ext fun p => ?_
      by_contra he
      exact hψ p he (dual_of_tailMomentum (n := 0) fun i => Fin.elim0 i)
    rw [h, map_zero]
  | succ k =>
    obtain ⟨D, rfl⟩ := NonGaussian.Wick.exists_reduced (N := 2) hW
    obtain ⟨u, rfl⟩ := physicsFourierFlatCLM_surjective _ ψ
    rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM]
    let f := OSReconstruction.unflattenSchwartzNPoint (d := 2) u
    change ⟪x, A f⟫_ℂ = 0
    suffices he : A f = 0 by rw [he, inner_zero_right]
    have hf : OSReconstruction.flattenSchwartzNPoint (d := 2) f = u := by
      ext z
      simp only [f, OSReconstruction.flattenSchwartzNPoint_apply,
        OSReconstruction.unflattenSchwartzNPoint_apply, ContinuousLinearEquiv.apply_symm_apply]
    let b := Fin.append (l ∘ Fin.rev) l
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine (hA f f).trans ((D.full_frequency (k+1+k) b (f.conjTensorProduct f)).symm.trans ?_)
    apply (D (k+1+k) b).toSpectralData.fullFrequencyDistribution_support
    intro p hp hs
    have hm (i : Fin (k+1)) :
        tailMomentum (flatPoint (section43SplitRightFlat 2 (k+1) (k+1) p)) i ∈
          Minkowski.closedFutureCone 2 := by
      rw [tailMomentum_right]
      exact tailMomentum_dual hs.1 _
    apply hp
    change physicsFourierFlatCLM
      (OSReconstruction.flattenSchwartzNPoint (d := 2) (f.conjTensorProduct f)) p = 0
    rw [flatten_conjTensorProduct_eq_reindex_tensor,
      physicsFourierFlatCLM_reindex_tensorProduct_apply, hf]
    exact mul_eq_zero_of_right _ (by
      by_contra hh
      exact hψ _ hh (dual_of_tailMomentum hm))

/-- The vanishing of one vacuum-to-vector distribution on one
neighborhood determines it on every joint test. -/
theorem spectral_zero (x : E) {y : Config 2 n} {V : Set (Config 2 n)}
    (hv : V ∈ 𝓝 y) (hz : ∀ f : Test 2 n, tsupport ⇑f ⊆ V → ⟪x, A f⟫_ℂ = 0)
    (f : Test 2 n) : ⟪x, A f⟫_ℂ = 0 := by
  let e := flattenCLEquivReal n (2 + 1)
  have hne : e.symm ⁻¹' V ∈ 𝓝 (e y) := e.symm.continuous.continuousAt.preimage_mem_nhds
    (by simpa using hv)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hne
  have hc : IsCone (ForwardConeFlat 2 n) := fun u hu t ht => forwardConeFlat_isCone 2 n t ht u hu
  have he : OSReconstruction.unflattenSchwartzNPoint (d := 2)
      (OSReconstruction.flattenSchwartzNPoint (d := 2) f) = f := by
    ext z
    simp only [OSReconstruction.unflattenSchwartzNPoint_apply,
      OSReconstruction.flattenSchwartzNPoint_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hh := spectral_local_zero (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    hc (rToEForwardConeFlat_salient n) (forwardConeFlat_nonempty 2 n) _
    (spectrum hW hA x) (e y) hr (by
      intro φ _ hφ
      rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM]
      change ⟪x, A (OSReconstruction.unflattenSchwartzNPoint (d := 2) φ)⟫_ℂ = 0
      apply hz
      intro z h
      have ht : e z ∈ tsupport ⇑φ := tsupport_comp_subset_preimage ⇑φ e.continuous h
      have h' : e.symm (e z) ∈ V := hsub (hφ ht)
      simpa using h') (OSReconstruction.flattenSchwartzNPoint (d := 2) f)
  rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM] at hh
  change ⟪x, A (OSReconstruction.unflattenSchwartzNPoint (d := 2)
    (OSReconstruction.flattenSchwartzNPoint (d := 2) f))⟫_ℂ = 0 at hh
  rwa [he] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh
end

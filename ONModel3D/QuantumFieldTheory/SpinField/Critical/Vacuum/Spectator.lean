module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.ClosedFace

/-! Adapted from OSReconstruction, Chapter VI NativeLocality
(ModularPhysics contributors, Apache-2.0). Approach the boundary along
all difference coordinates except the selected spacelike one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

def spectator (D : Reduced N) (l : Fin (k+1) → Fin N) (j : Fin k) (u : ℝ)
    (φ : Test 2 k) :=
  facePair D l (flattenCLEquivReal k 3 (osiiAdjacentSpectatorHeight (d := 2) j))
    (osiiFlatten_mem_closure_productCone (osiiAdjacentSpectatorHeight_mem_closure j)) u
    (OSReconstruction.flattenSchwartzNPoint (d := 2) φ)

theorem spectator_tendsto (D : Reduced N) (l : Fin (k+1) → Fin N) (j : Fin k) (φ : Test 2 k) :
    Tendsto (fun u => spectator D l j u φ) (𝓝[>] (0 : ℝ))
      (𝓝 ((D k l).boundaryDistribution φ)) := by
  have he : OSReconstruction.unflattenSchwartzNPoint
      (OSReconstruction.flattenSchwartzNPoint (d := 2) φ) = φ := by
    ext x
    simp only [OSReconstruction.unflattenSchwartzNPoint_apply,
      OSReconstruction.flattenSchwartzNPoint_apply,ContinuousLinearEquiv.symm_apply_apply]
  simpa only [spectator,he] using
    facePair_tendsto D l (flattenCLEquivReal k 3 (osiiAdjacentSpectatorHeight (d := 2) j))
      (osiiFlatten_mem_closure_productCone (osiiAdjacentSpectatorHeight_mem_closure j))
      (OSReconstruction.flattenSchwartzNPoint (d := 2) φ)

def shiftedKernel (D : Reduced N) (l : Fin (k+1) → Fin N) (y : Config 2 k)
    (u : ℝ) (x : Config 2 k) :=
  analyticKernel D l (BHW.reducedDiffSection (k+1) 2
    (fun j μ => (x j μ : ℂ) + (u : ℂ) * (y j μ : ℂ) * Complex.I))

theorem Coherent.spectator_integral (h : Coherent D) (l : Fin (k+1) → Fin N) (j : Fin k)
    (φ : Test 2 k) (hc : HasCompactSupport ⇑φ)
    (hs : ∀ x ∈ tsupport ⇑φ, MinkowskiSpace.IsSpacelike 2 (x j)) {u : ℝ} (hu : 0 < u) :
    spectator D l j u φ =
      ∫ x, shiftedKernel D l (osiiAdjacentSpectatorHeight j) u x * φ x := by
  let y := flattenCLEquivReal k 3 (osiiAdjacentSpectatorHeight (d := 2) j)
  have hy : y ∈ closure (osiiReducedForwardFlatCone 2 k) :=
    osiiFlatten_mem_closure_productCone (osiiAdjacentSpectatorHeight_mem_closure j)
  let yu := u • y
  have hyu : yu ∈ closure (osiiReducedForwardFlatCone 2 k) :=
    osiiCone_smul_mem_closure osiiReducedForwardFlatCone_isCone hy hu
  have hyblock (r : Fin k) (μ : Fin 3) :
      BHW.unflattenCfgReal k 2 yu r μ = u * osiiAdjacentSpectatorHeight (d := 2) j r μ := by
    simp [yu,y,BHW.unflattenCfgReal,flattenCLEquivReal_apply,smul_eq_mul]
  have hzero : BHW.unflattenCfgReal k 2 yu j = 0 := by
    ext μ
    rw [hyblock]
    simp [osiiAdjacentSpectatorHeight]
  have hother (r : Fin k) (hr : r ≠ j) : BHW.InOpenForwardCone 2 (BHW.unflattenCfgReal k 2 yu r) := by
    have he : BHW.unflattenCfgReal k 2 yu r = u • canonicalReducedDirection (d := 2) k r := by
      ext μ
      rw [hyblock]
      simp [osiiAdjacentSpectatorHeight,hr,smul_eq_mul]
    rw [he]
    exact BHW.inOpenForwardCone_smul_pos (canonicalReducedDirection_mem_productForwardConeReal k r) hu
  let f := OSReconstruction.flattenSchwartzNPoint (d := 2) φ
  have hfc : HasCompactSupport ⇑f := hc.comp_homeomorph (flattenCLEquivReal k 3).symm.toHomeomorph
  have hfs : ∀ x ∈ tsupport ⇑f, MinkowskiSpace.IsSpacelike 2 (BHW.unflattenCfgReal k 2 x j) :=
    fun x hx => hs ((flattenCLEquivReal k 3).symm x)
      (tsupport_comp_subset_preimage ⇑φ (flattenCLEquivReal k 3).symm.continuous hx)
  have he : facePair D l yu hyu 1 f = spectator D l j u φ := by
    dsimp only [facePair,spectator,yu]
    rw [osiiClosedConeDampedTest_smul (osiiReducedForwardFlatCone 2 k)
      osiiReducedForwardFlatCone_isCone y hy _ hu]
  rw [← he,h.facePair_integral l yu hyu f hfc
    (fun x hx => osiiFlatEuclideanHolomorphicDomain_of_mixedSpacelike j x yu
      (hfs x hx) hzero hother),integral_flatten_change_of_variables k 3]
  apply integral_congr_ae
  filter_upwards with x
  have hf : f (flattenCLEquivReal k 3 x) = φ x :=
    congrArg φ ((flattenCLEquivReal k 3).symm_apply_apply x)
  rw [hf]
  apply congrArg (fun w : ComplexConfig 2 k =>
    analyticKernel D l (BHW.reducedDiffSection (k+1) 2 w) * φ x)
  ext r μ
  simp [BHW.unflattenCfg,flattenCLEquivReal_apply,yu,y,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end

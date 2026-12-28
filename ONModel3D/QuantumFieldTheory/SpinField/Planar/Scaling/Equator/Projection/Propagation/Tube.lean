module

public import UniqueCFT.Conformal.Tube.Boundary
import OSReconstruction.SCV.LocalBoundaryUniqueness
import OSReconstruction.SCV.BochnerTubeTheorem

/-!
# Propagation from a neighborhood of the total diagonal

Flatten the absolute forward tube to apply distributional uniqueness
on a single real ball. The identity theorem extends the vanishing
throughout the tube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Filter MeasureTheory Metric SCV
open scoped Topology

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ} {w : Test 2 n → ℂ}

theorem tube_zero (hb : UniqueCFT.Tube.Boundary F w)
    {U : Set (Config 2 n)} (hu : U ∈ 𝓝 0)
    (hz : ∀ f : Test 2 n, HasCompactSupport ⇑f → tsupport ⇑f ⊆ U → w f = 0) :
    ∀ z ∈ forwardTube 2 n, F z = 0 := by
  let e := flattenCLEquiv n 3
  let eR := flattenCLEquivReal n 3
  let G := F ∘ e.symm
  have hf := hb.holo
  rw [IsingI.forwardTube_eq] at hf
  have hg : DifferentiableOn ℂ G (TubeDomain (ForwardConeFlat 2 n)) :=
    differentiableOn_flatten hf
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (eR.symm.continuous.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (eR.symm 0) by rw [map_zero]; exact hu))
  have ho := forwardConeFlat_isOpen 2 n
  have hc := forwardConeFlat_isCone 2 n
  have hl := local_distributional_uniqueness_tube ho hc 0 hr
    (hg.mono Set.inter_subset_right) (by
      intro φ hφ hs η hη
      obtain ⟨y, hy, rfl⟩ := hη
      have hp := hφ.comp_homeomorph eR.toHomeomorph
      let f : Test 2 n := hp.toSchwartzMap ((φ.smooth ⊤).comp eR.contDiff)
      have ht : tsupport ⇑f ⊆ U := by
        intro x hx
        have ha : eR x ∈ tsupport ⇑φ := tsupport_comp_subset_preimage ⇑φ eR.continuous hx
        have hu' : eR.symm (eR x) ∈ U := hsub (hs ha)
        simpa using hu'
      have h := hb.limit f hp y ((IsingI.forwardDirection_iff _).mpr hy)
      rw [hz f hp ht] at h
      refine h.congr' (Eventually.of_forall fun t => ?_)
      change _ = ∫ x, G (fun i => (x i : ℂ) + t * (eR y i : ℂ) * Complex.I) * φ x
      rw [integral_flatten_change_of_variables n 3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have he : e.symm (fun i => (eR x i : ℂ) + t * (eR y i : ℂ) * Complex.I) =
          approach x y t := by
        funext i j
        simp only [e, eR, flattenCLEquiv_symm_apply, flattenCLEquivReal_apply,
          Equiv.symm_apply_apply, approach]
      change F (approach x y t) * φ (eR x) = F (e.symm _) * φ (eR x)
      rw [he])
  intro z hz
  have hzt : e z ∈ TubeDomain (ForwardConeFlat 2 n) := by
    rw [← forwardTube_flatten_eq_tubeDomain]
    rw [IsingI.forwardTube_eq] at hz
    exact Set.mem_image_of_mem _ hz
  have ht : Tendsto (fun t : ℝ => t • e z) (𝓝[>] 0) (𝓝 (realEmbed 0)) := by
    have he : (0 : ℝ) • e z = realEmbed 0 := by ext i; simp [realEmbed]
    exact he ▸ (continuous_id.smul continuous_const).continuousWithinAt
  obtain ⟨t, ht, hball⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (ball_mem_nhds _ (show 0 < r/8 by positivity)))).exists
  have hmem : t • e z ∈ TubeDomain (ForwardConeFlat 2 n) := by
    change (fun i => (t • e z i).im) ∈ ForwardConeFlat 2 n
    simp only [Complex.smul_im]
    exact hc t ht _ hzt
  have he : G =ᶠ[𝓝 (t • e z)] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hball, (tubeDomain_isOpen ho).mem_nhds hmem]
      with w hw hw'
    exact hl w ⟨hw, hw'⟩
  have hzero := identity_theorem_SCV (tubeDomain_isOpen ho)
    ((tubeDomain_convex (forwardConeFlat_convex 2 n)).isConnected ⟨_, hmem⟩)
    hg (differentiableOn_const 0) hmem he
  simpa only [G, Function.comp_apply, e.symm_apply_apply] using hzero hzt

theorem boundary_zero (hb : UniqueCFT.Tube.Boundary F w)
    (hz : ∀ z ∈ forwardTube 2 n, F z = 0)
    {f : Test 2 n} (hf : HasCompactSupport ⇑f) : w f = 0 := by
  obtain ⟨η, hη⟩ := forwardConeAbs_nonempty 2 n
  have hη' := (IsingI.forwardDirection_iff _).mpr hη
  refine tendsto_nhds_unique (hb.limit f hf η hη') (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
    mul_eq_zero_of_left (hz _ (IsingI.approach_mem_forwardTube hη' ht x)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation
end

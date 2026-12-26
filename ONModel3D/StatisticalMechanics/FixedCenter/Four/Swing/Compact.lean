module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Definition

/-! Compact-set estimates for angular integrals. The inputs to the complex exponential include the shifted angle readings, which range over a fixed compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem average_lipschitz {S : Set X} (hS : IsCompact S) {f : X × Y → ℂ}
    (hf : ContDiff ℝ 1 f) {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b : Ω → Y} (hb : Continuous b) :
    ∃ L, LipschitzOnWith L (fun x => (∫ w, f (x,b w) ∂μ).re) S := by
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hS.prod (isCompact_range hb)) hf.locallyLipschitz.locallyLipschitzOn
  have hi (x : X) : Integrable (fun w => f (x,b w)) μ :=
    (hf.continuous.comp (continuous_const.prodMk hb)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.dist_eq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← integral_sub (hi x) (hi y)]
  have h (w : Ω) : ‖f (x,b w) - f (y,b w)‖ ≤ L * dist x y := by
    have hw := hL.dist_le_mul (x,b w) ⟨hx,Set.mem_range_self w⟩
      (y,b w) ⟨hy,Set.mem_range_self w⟩
    simpa only [← dist_eq_norm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hw
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun w => f (x,b w) - f (y,b w)) (ae_of_all _ h)

omit [NormedSpace ℝ X] in
theorem log_lipschitz {S : Set X} (hS : IsCompact S) {f : X → ℝ}
    (hf : ∃ L, LipschitzOnWith L f S) (hp : ∀ x ∈ S, 0 < f x) :
    ∃ L, LipschitzOnWith L (fun x => log (f x)) S := by
  obtain ⟨L,hL⟩ := hf
  have hh : LocallyLipschitzOn (f '' S) log := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨K,U,hU,hK⟩ := (contDiffAt_log (n := 1) |>.mpr
      (hp x hx).ne').exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hS.image_of_continuousOn hL.continuousOn) hh
  exact ⟨K * L,hK.comp hL (Set.mapsTo_image _ _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end

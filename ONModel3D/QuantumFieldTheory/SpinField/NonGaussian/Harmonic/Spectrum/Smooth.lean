module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Derivative
public import Mathlib.Geometry.Manifold.SmoothApprox

/-! Smooth tests with compact support determine a locally finite momentum measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

theorem smooth_ext {μ ρ : Measure Plane} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ρ]
    (h : ∀ g : Plane → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ y, g y ∂μ) = ∫ y, g y ∂ρ) : μ = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ha (n : ℕ) := f.continuous.exists_contDiff_approx 1 (continuous_const (y := ε n))
    (fun _ => hε n)
  choose g hd he hs using ha
  have hc : HasCompactSupport f := f.hasCompactSupport
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.of_support_subset_isCompact hc.isCompact ((hs n).trans (subset_tsupport f))
  have hl (σ : Measure Plane) [IsLocallyFiniteMeasure σ] :
      Tendsto (fun n => ∫ y, g n y ∂σ) atTop (𝓝 (∫ y, f y ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => (tsupport f).indicator (fun _ => (1:ℝ)) y + ‖f y‖)
      (fun n => (hd n).continuous.aestronglyMeasurable) ?_ ?_ ?_
    · exact ((integrableOn_const hc.isCompact.measure_lt_top.ne).integrable_indicator
        hc.isCompact.measurableSet).add (f.continuous.integrable_of_hasCompactSupport hc).norm
    · refine fun n => .of_forall fun y => ?_
      by_cases hy : g n y = 0
      · rw [hy,norm_zero]
        exact add_nonneg (indicator_nonneg (fun _ _ => one_pos.le) _) (norm_nonneg _)
      rw [indicator_of_mem (subset_tsupport f (hs n hy))]
      have hle : ε n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
      exact (norm_le_norm_sub_add (g n y) (f y)).trans
        (add_le_add_left (by rw [← dist_eq_norm]; exact (he n y).le.trans hle) _)
    · refine .of_forall fun y => tendsto_iff_dist_tendsto_zero.mpr ?_
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (he n y).le)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  exact tendsto_nhds_unique ((hl μ).congr' (.of_forall fun n =>
    h (g n) (by simpa using hd n) (hgc n))) (hl ρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end

module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Transform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart

/-! Concentration after inversion and the physical quarter-scale dilation.
The estimate is uniform in the shape of the positive bump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling
open Planar.Stress.Multiple.Expansion.Window (placeTest placeTest_apply placeTest_compact kelvin kelvin_acts)
open Uniqueness.Rank.Radial.Wall (quarter)
open Planar.Recovery.Layer.Match.Sphere (scale_support)
open Planar.Scaling.FirstZero.Ball (integrate pull weight)
open UniqueCFT.Kelvin (Good)

variable {z : Point 2} {r : ℝ} {g : RealTest}

private theorem weighted (Δ : ℝ) (hg : Good g) :
    Integrable (fun x => density Δ x * g x) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_) hg.1.mul_left
  intro x hx
  have hs : x ∈ tsupport ⇑g := by
    refine closure_minimal ?_ (isClosed_tsupport g) hx
    exact fun _ h => subset_tsupport g (right_ne_zero_of_mul h)
  exact (density_continuous Δ (hg.nonzero hs)).mul g.continuous.continuousAt

theorem Bump.near (Δ : ℝ) (hz : radius z = 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ r < δ, ∀ (_hr : r < 1/16) (b : Bump z r),
      |(∫ x, transform Δ b.g x) - 1| ≤ ε ∧
      ∀ x ∈ tsupport ⇑(transform Δ b.g), dist x z < ε := by
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num [radius] at hz
  have hc : ContinuousAt (fun x => quarter.val • UniqueCFT.Kelvin.inv x) z :=
    (show ContinuousAt (fun _ : Point 2 => quarter.val) z from continuousAt_const).smul
      (UniqueCFT.Kelvin.inv_smooth hn).continuousAt
  have he : quarter.val • UniqueCFT.Kelvin.inv z = z := by
    change (1/4:ℝ) • (radius z ^ 2)⁻¹ • z = z
    rw [smul_smul,hz]
    norm_num
  obtain ⟨s,hs,h₁⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨t,ht,h₂⟩ := Metric.continuousAt_iff.mp (density_continuous Δ hn) ε hε
  refine ⟨min s t,lt_min hs ht,fun r hδ hr b => ⟨?_,?_⟩⟩
  · have hi : Integrable ⇑b.g := b.g.continuous.integrable_of_hasCompactSupport b.compact
    rw [transform_mass Δ (b.good hz hr),← b.integral,
      ← integral_sub (weighted Δ (b.good hz hr)) hi,← Real.norm_eq_abs]
    have hb : ∀ x, ‖density Δ x * b.g x - b.g x‖ ≤ ε * b.g x := by
      intro x
      by_cases hx : b.g x = 0
      · simp [hx]
      have hh := h₂ ((b.support x (subset_tsupport b.g hx)).trans (lt_min_iff.mp hδ).2)
      rw [density_unit Δ hz,Real.dist_eq] at hh
      rw [Real.norm_eq_abs,← sub_one_mul,abs_mul,abs_of_nonneg (b.nonneg _)]
      exact mul_le_mul_of_nonneg_right hh.le (b.nonneg _)
    refine (norm_integral_le_of_norm_le (hi.const_mul ε) (.of_forall hb)).trans ?_
    rw [integral_const_mul,b.integral,mul_one]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := transform_support Δ (b.good hz hr) hx
  have hh := h₁ ((b.support y hy).trans (lt_min_iff.mp hδ).1)
  rwa [he] at hh

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end

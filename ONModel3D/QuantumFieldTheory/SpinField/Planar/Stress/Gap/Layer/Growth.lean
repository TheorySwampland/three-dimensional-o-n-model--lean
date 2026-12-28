module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Model
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-!
# The plane growth bound from the prediction degree

Use the same fraction of the physical separation on both sides.
The wall constant and the two source constants are independent of
that separation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Layer

open Grading

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℝ E}
    {H : ℝ → Form E} {C : ℝ} {k : ℕ}

variable (P : Model ν n L p H)

private theorem mirror_gap (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    ∀ᶠ j in atTop, 16 * (⌊(u / 32) * n j⌋₊ : ℝ) <
      dist (0 : Site) (twice ⌊u/2 * n j⌋₊) := by
  have h := (PointSource.fraction_limit hn (by positivity : 0 < u / 32)).const_mul 16
  have hx := (twice_limit hn (half_pos hu)).norm
  have hn' : ‖(2 * (u / 2)) • axis (d := 2) 2‖ = u := by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), norm_smul, Real.norm_of_nonneg hu.le,
      axis, Pi.norm_single, norm_one, mul_one]
  rw [hn'] at hx
  filter_upwards [h.eventually_lt hx (by linarith)] with j hj
  apply (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
  rw [dist_zero_left, mul_left_comm _ 16, ← norm_sample_site]
  exact hj

include P in
theorem Model.growth (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (x : L) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), H r x x ≤ C * r ^ (-2 * p) := by
  obtain ⟨A, hA, ha⟩ := P.inner x
  obtain ⟨B, hB, hb⟩ := P.outer x
  obtain ⟨D, hD, hd⟩ := wall_of_twist hν ht 2
  have hscale : Tendsto (fun r : ℝ => r / 32) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_div] using!
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const 32
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr (by norm_num)
  refine ⟨D * (A * B) * (32 : ℝ) ^ (2*p), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hscale.eventually ha, hscale.eventually hb]
    with r hr h₁ h₂
  have hr' : 0 < r := hr
  have hu : 0 < r/32 := by positivity
  have hg := fraction_grows hn hu
  have hlim := P.pair _ (half_pos hr') x x
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [hg.eventually hd, hg.eventually_gt_atTop 0, mirror_gap hn hr', h₁, h₂,
    (P.left x).support_fraction hu, (P.right x).support_fraction hu] with
    j hj hpos hsep hA' hB' hs hs'
  have hh := mixed_bound hν hpos hj hsep ((P.left x).bounded j) ((P.right x).bounded j)
    (dependsOn_box_mono hs ((P.left x).support j)) (dependsOn_box_mono hs' ((P.right x).support j))
  refine (le_abs_self _).trans (hh.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hA' hB' (prediction_nonneg ..) (by positivity)) hD.le).trans_eq ?_))
  rw [Real.div_rpow hr'.le (by norm_num : (0 : ℝ) ≤ 32),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 32), div_inv_eq_mul,
    show -2 * p = -p + -p by ring, Real.rpow_add hr', two_mul p,
    Real.rpow_add (by norm_num : (0 : ℝ) < 32)]
  ring

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end

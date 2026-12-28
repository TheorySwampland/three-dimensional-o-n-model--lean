module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Affinity

/-! Uniform comparison with a positive wave passes to the
actual projection of the original vector on that wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

variable {A : Type} [MeasurableSpace A] {μ : Measure A}
  {u w : Lp ℝ 2 μ}

theorem clip_mono (hu : 0 ≤ᵐ[μ] ⇑u) (w : Lp ℝ 2 μ) {a b : ℝ} (ha : a ≤ b) :
    ‖Lp.posPart (w - b • u)‖ ≤ ‖Lp.posPart (w - a • u)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  have he (t : ℝ) : ∀ᵐ x ∂μ, Lp.posPart (w - t • u) x = max (w x - t*u x) 0 := by
    filter_upwards [Lp.coeFn_sub w (t • u),Lp.coeFn_smul t u,Lp.coeFn_posPart (w - t • u)]
      with x hs ht hp
    rw [hp,hs,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul]
  filter_upwards [hu,he a,he b] with x hx ha' hb'
  rw [ha',hb',Real.norm_of_nonneg (le_max_right ..),Real.norm_of_nonneg (le_max_right ..)]
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right ha hx) _) le_rfl

theorem projection_tail {K : ℝ} (hk : 0 ≤ K)
    (hw : 0 ≤ᵐ[μ] ⇑w) (hu : 0 ≤ᵐ[μ] ⇑u) :
    ‖Lp.posPart (w - (2*K^2) • (⟪u,w⟫_ℝ • u))‖ ≤
      2 * ‖Lp.posPart (w - (K * ‖w‖) • u)‖ := by
  rw [smul_smul]
  have hm := overlap_lower K u hw
  have hp := inner_nonneg hu hw
  rcases le_total ‖w‖ (2 * ‖Lp.posPart (w - (K * ‖w‖) • u)‖) with h | h
  · exact (clip_le hw hu (by positivity)).trans h
  have he : ‖w‖ ≤ 2*K * ⟪u,w⟫_ℝ := by linarith only [hm,h]
  have ha : K * ‖w‖ ≤ 2*K^2 * ⟪u,w⟫_ℝ :=
    (mul_le_mul_of_nonneg_left he hk).trans_eq (by ring)
  exact (clip_mono hu w ha).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

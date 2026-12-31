module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Origin
import Mathlib.Tactic.Positivity

/-! Translate the origin of an analytic coefficient curve. A single smaller
ball and a geometric bound work at every sufficiently small real center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Filter
open scoped Topology NNReal ENNReal

namespace Coefficients

variable {M : ℝ} {s : ℝ≥0} {t : ℝ}

theorem moving (f : ℝ → Values F) (ha : AnalyticAt ℝ f 0) :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (s : ℝ) ∧ ∃ d : Coefficients F M, d.Taylor f s t := by
  obtain ⟨p,R,h⟩ := ha
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr'
  have hr₀ : 0 < (r : ℝ) := ENNReal.coe_pos.mp hr
  have hs₀ : 0 < (s : ℝ) := hs
  obtain ⟨C,hC,hb⟩ := Path.shifted_bound (hs'.trans_le h.r_le)
  let M := max 1 (max C (s : ℝ)⁻¹)
  have hM : 1 ≤ M := le_max_left _ _
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  refine ⟨M,hM,s,hs,?_⟩
  filter_upwards [ht.eventually_le_const hr₀,ht.eventually (gt_mem_nhds hs₀)] with t h₁ h₂
  have h₃ : (‖t‖₊ : ℝ≥0∞) ≤ r := ENNReal.coe_le_coe.mpr h₁
  have h₄ : (s : ℝ≥0∞) < R - ‖t‖₊ := by
    rw [lt_tsub_iff_right,add_comm]
    exact (add_le_add_left h₃ _).trans_lt hs'
  have he := (h.changeOrigin (h₃.trans_lt hr')).mono (ENNReal.coe_pos.mpr hs) h₄.le
  rw [zero_add] at he
  have hd (j : ℕ) : ‖p.changeOrigin t j‖ ≤ M^(j+1) := by
    refine ((le_div_iff₀ (pow_pos hs₀ j)).mpr (hb t h₁ j)).trans ?_
    rw [div_eq_mul_inv,← inv_pow,pow_succ']
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (pow_le_pow_left₀ (inv_pos.mpr hs₀).le
        ((le_max_right _ _).trans (le_max_right _ _)) _) (by positivity) (zero_le_one.trans hM)
  obtain ⟨d,hd⟩ := of_series (F := F) (p.changeOrigin t) hM hd
  exact ⟨h₂,d,_,he,hd⟩

end Coefficients

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Cost
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Reserve a single positive radius for every smaller exterior transfer disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Filter Metric
open Real (exp)
open scoped Topology

theorem terminal_disk (b L : ℝ) (d : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℝ, 0 < s → s ≤ ε →
      exp (4*b*s*d) ≤ 2 ∧ exp (2*b*s) ≤ 3/2 ∧ L*s ≤ 1/2 := by
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, exp (4*b*s*d) < 2 :=
    (show ContinuousAt (fun s : ℝ => exp (4*b*s*d)) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ s : ℝ in 𝓝 0, exp (2*b*s) < 3/2 :=
    (show ContinuousAt (fun s : ℝ => exp (2*b*s)) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  have h₃ : ∀ᶠ s : ℝ in 𝓝 0, L*s < 1/2 :=
    (show ContinuousAt (fun s : ℝ => L*s) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and h₃))
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ε < r := gt_mem_nhds hr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with ε hε s hs hs'
  have hm := h (show s ∈ ball (0:ℝ) r by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hs] using hs'.trans_lt hε)
  exact ⟨hm.1.le,hm.2.1.le,hm.2.2.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end

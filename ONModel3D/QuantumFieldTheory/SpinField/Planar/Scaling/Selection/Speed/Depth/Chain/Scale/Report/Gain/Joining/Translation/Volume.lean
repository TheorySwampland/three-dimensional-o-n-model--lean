module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Deleting any subset of weights costs at most one volume factor per coefficient order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric

namespace Tilt.Disk

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {t : Tilt A} {δ K : ℝ} (h : Disk t δ K)
    (S : Finset Site) (w : Site → A)

include h

theorem regular : DifferentiableOn ℂ (t.pay S w) (ball 0 (t.disk δ)) := by
  intro z hz
  have hp := scan_analytic t.base (t.raw_support ∅) (h.analytic hz ∅)
  have he : t.partition z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h.lower hz))
  exact ((h.analytic hz S w).div hp he).differentiableAt.differentiableWithinAt

theorem norm {z : ℂ} (hz : z ∈ ball (0:ℂ) (t.disk δ)) : ‖t.pay S w z‖ ≤ 3 := by
  rw [pay,norm_div]
  have hl := h.lower hz
  rw [div_le_iff₀ (by linarith : 0 < ‖t.partition z‖)]
  linarith only [hl,h.upper hz S w]

theorem volume (k : ℕ) :
    |t.density S k w| ≤ 3 * (2 * (t.zone.card + 1:ℝ) / δ)^k := by
  have hδ := h.pos
  have hd : 0 < t.disk δ := by unfold disk; positivity
  have hh := half_lt_self hd
  refine (jet_le (h.regular S w) (half_pos hd) hh
    (fun z hz => h.norm S w (Metric.sphere_subset_ball hh hz)) k).trans_eq ?_
  rw [div_eq_mul_inv,← inv_pow]
  congr 2
  unfold disk
  field_simp

theorem growth {M : ℝ} (hc : (t.zone.card:ℝ) + 1 ≤ M) (k : ℕ) :
    |t.density S k w| ≤ 3 * (2 * M / δ)^k := by
  have hδ := h.pos
  apply (h.volume S w k).trans
  gcongr

end Tilt.Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end

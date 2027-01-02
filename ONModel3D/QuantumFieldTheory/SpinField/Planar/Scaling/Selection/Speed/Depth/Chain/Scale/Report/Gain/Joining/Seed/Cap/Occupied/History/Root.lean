module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An isolated root has no cost below its own scale and costs one logarithm above it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

open Spherical.Atlas.Gap (outerCost outerCost_pos)
open Real (log)

namespace Cloud

theorem root_zero (z : Space) (hs : 0 < s) : (root z hs).cost s = 0 := by
  unfold cost total
  rw [integral_Ioc_eq_integral_Ioo]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo
    (g := fun _ : ℝ => (0:ℝ)) ?_) (integral_zero ..)
  intro t ht
  have he : cover (root z hs).point (root z hs).height t = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
    exact ht.2.not_ge hi
  simp [density,mass,he]

theorem root_price (hz : ‖z‖ = 1) (hs : 0 < s) (h : s ≤ D) :
    (root z hs).cost D ≤ outerCost * log (D/s) := by
  have he := Atlas.Gap.extend (p := (root z hs).point) hz (fun _ => (dist_self _).trans_le hs.le)
    (root z hs).pos hs h
  exact he.trans (by rw [show total _ _ s = 0 from root_zero z hs,zero_add])

theorem tax_nonneg {H : ℝ} (h : 1 ≤ H) : 0 ≤ tax H := by
  have hp := outerCost_pos
  have hu := unitVolume_pos
  have hh := Real.log_nonneg h
  unfold tax
  positivity

theorem short_price (hz : ‖z‖ = 1) (hs : 0 < s) (hd : s ≤ d) (h : D ≤ d) :
    (root z hs).cost D ≤ tax (d/s) := by
  have hu := unitVolume_pos
  have hp := outerCost_pos
  have hh := Real.log_nonneg ((one_le_div hs).mpr hd)
  refine ((root z hs).mono h).trans ((root_price hz hs hd).trans ?_)
  unfold tax
  exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right
    (by norm_num)) hh (by positivity)

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end

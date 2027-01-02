module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The first occupied sites may fill a ball. Their collective cost at the ball scale is proportional to its volume in mesh units. -/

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

variable {R r : ℝ}

theorem below (c : Cloud) (hc : ∀ i, s ≤ c.height i) : c.cost s = 0 := by
  unfold cost total
  rw [integral_Ioc_eq_integral_Ioo]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo
    (g := fun _ : ℝ => (0:ℝ)) ?_) (integral_zero ..)
  intro t ht
  have he : cover c.point c.height t = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
    exact ht.2.not_ge ((hc i).trans hi)
  simp [density,Atlas.Gap.mass,he]

theorem volume_bound (c : Cloud) (hc : ∀ i, s ≤ c.height i)
    (hz : ‖z‖ = 1) (hp : ∀ i, dist (c.point i) z ≤ r)
    (hs : 0 < s) (hr : s ≤ r) :
    c.cost r ≤ outerCost * (r/s)^3 := by
  have hx := outerCost_pos
  have hr' := hs.trans_le hr
  have hv : IntegrableOn (fun t : ℝ => (t^4)⁻¹) (Ioc s r) :=
    (((continuousOn_id.pow 4).inv₀ fun t (ht : t ∈ Icc s r) =>
      (pow_pos (hs.trans_le ht.1) 4).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  rw [c.split hs.le hr,c.below hc,zero_add,div_pow,div_eq_mul_inv,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Belt.integral_bound hs hr) (by positivity))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (c.integrable hs.le _) (hv.const_mul _) measurableSet_Ioc ?_
  intro t ht
  rw [density,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((Atlas.Gap.mass_mono _ _ ht.2).trans
    (Atlas.Gap.mass_upper hz hp hr')) (by positivity)

theorem horizon (c : Cloud) (hc : ∀ i, s ≤ c.height i)
    (hz : ‖z‖ = 1) (hp : ∀ i, dist (c.point i) z ≤ L)
    (hs : 0 < s) (hr : s ≤ r) (hl : r ≤ L) (hR : r ≤ R) (hd : D ≤ R) :
    c.cost D ≤ outerCost * ((L/s)^3 + log (R/r)) := by
  have hr' := hs.trans_le hr
  have hl' := hr'.trans_le hl
  refine (c.mono (le_max_left D L)).trans ((Atlas.Gap.extend hz hp c.pos hl'
    (le_max_right ..)).trans ?_)
  rw [mul_add]
  refine add_le_add (c.volume_bound hc hz hp hs (hr.trans hl))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hl'.trans_le (le_max_right ..))
      hl') ?_) outerCost_pos.le)
  rcases le_total L D with h|h
  · rw [max_eq_left h]
    exact div_le_div₀ (hr'.trans_le hR).le hd hr' hl
  rw [max_eq_right h,div_self hl'.ne']
  exact (one_le_div hr').mpr hR

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end

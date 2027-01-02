module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Root
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Add a site near an existing center. One bound applies on either side of the integration cutoff. -/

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

theorem attach (c : Cloud) (i : c.I) (hz : ‖z‖ = 1) (hs : 0 < s)
    (hi : c.height i ≤ d) (ht : dist z (c.point i) ≤ d) (hd : s ≤ d) (hD : D ≤ 1) :
    (c.add (root z hs)).cost D ≤ c.cost D + tax (d/s) := by
  rcases le_total D d with h|h
  · exact (c.subadd _ D).trans (add_le_add le_rfl (short_price hz hs hd h))
  have hu := unitVolume_pos
  have hp := outerCost_pos
  have hh := Real.log_nonneg ((one_le_div hs).mpr hd)
  have he := Atlas.Gap.append c.pos i hi (q := fun _ : Unit => z)
    (c := fun _ => s) (fun _ => hz) (fun _ => ht) hs (fun _ => le_rfl) hd h hD
  refine he.trans (add_le_add le_rfl ?_)
  rw [Fintype.card_unit,Nat.cast_one,one_mul,tax]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) (by positivity)

theorem link (c : Cloud) (i : c.I) (hz : ‖z‖ = 1) (hs : 0 < s)
    (hi : c.height i ≤ L*s) (ht : dist z (c.point i) ≤ L*s) (hL : 1 ≤ L) (hD : D ≤ 1) :
    (c.add (root z hs)).cost D ≤ c.cost D + tax L :=
  (c.attach i hz hs hi ht (le_mul_of_one_le_left hs.le hL) hD).trans_eq
    (by rw [mul_div_cancel_right₀ _ hs.ne'])

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end

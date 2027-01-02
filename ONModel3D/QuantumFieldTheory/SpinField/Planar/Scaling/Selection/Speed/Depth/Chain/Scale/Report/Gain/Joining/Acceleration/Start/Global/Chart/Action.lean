module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Adaptive
import Mathlib.Tactic.Linarith

/-! The cloud price of a newly added resolving arm is controlled by the ratio between clipped reach and the bottom endpoint scale. If an auxiliary point lies closer still, the long part has zero cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)
variable {a b : Cloud} {s : ℝ}
open Network.Volume (unitVolume unitVolume_pos)
open Acceleration.Start.Global.Background (extra)
variable {R δ : ℝ}

def chargeCluster (k : ℕ) (L δ : ℝ) :=
  16*unitVolume * (L + 3) + k * (16*unitVolume) * (Real.log (4/δ) + 3)

theorem bottom_ratio (hR : 1 ≤ R) (hs : 0 < s) (hr : 0 < r)
    (he : r ≤ R*s) : Real.log (r / min s r) ≤ Real.log R := by
  apply Real.log_le_log (div_pos hr (lt_min hs hr))
  rw [div_le_iff₀ (lt_min hs hr)]
  rcases le_total s r with h | h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  exact le_mul_of_one_le_left hr.le hR

theorem adaptive_shift (a : Cloud) (g v : Graph) (hy : ‖y‖ = 1)
    (hd : 0 < d) (hd₀ : d ≤ 1) (hs : 0 < s) (hs₀ : 4*s ≤ d)
    (hR : 1 ≤ R) (he : adaptive a d g y ≤ R*s)
    (hn : ∀ i, dist (v.point i) y ≤ 4*s) (hc : ∀ i, δ*s ≤ v.initialScale i)
    (hδ : 0 < δ) (hδ₀ : δ ≤ 4) :
    extra (Registration.Patch.union g v).point (Registration.Patch.union g v).initialScale
      a.point a.height d - extra g.point g.initialScale a.point a.height d ≤
      chargeCluster v.word.1 (Real.log R) δ := by
  let b := (Cloud.actual g).add a
  have hr := adaptive_pos hd a g y
  have ht := lt_min hs hr
  have h₁ := cloud_cover a (Cloud.root y ht) g v d
  have h₂ := charge_ends b hs ht (min_le_left ..) hd₀ hs₀ hδ hδ₀ hn hc
  have h₃ := clipped_append b hy ht (min_le_right ..) hd₀
  have h₄ := mul_le_mul_of_nonneg_left (bottom_ratio hR hs hr he)
    (mul_pos (by norm_num : 0 < (16:ℝ)) unitVolume_pos).le
  unfold extra
  rw [sub_sub_sub_cancel_right]
  change ((Cloud.actual (Registration.Patch.union g v)).add a).cost d - b.cost d ≤ _
  change 16*unitVolume*Real.log (clipped b d y / min s (adaptive a d g y)) ≤ _ at h₄
  change ((Cloud.actual (Registration.Patch.union g v)).add a).cost d ≤
    ((b.add (Cloud.root y ht)).add (Cloud.actual v)).cost d at h₁
  rw [chargeCluster]
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end

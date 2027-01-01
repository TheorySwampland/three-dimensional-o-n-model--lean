module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the field at the distant point and cutting the origin
component at any radius above one preserve the same local charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

open Equator.Quiet.Profile.Price (Paid)
open Source.Expansion (counter counter_nonneg counter_le)
open Source.Tail.Remove (Charged)
open Moment.Endpoint (sensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {S : Shell F.ν A G} {q p D l b r d H U X : ℝ} {z : Site}

open Source.Tail.Outer (field hole)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero)

def truncated (F : Frame) (f : Point 2 → ℝ) (z : Site) (r t : ℝ) :=
  F.removed t 0 (field F r z f)

theorem near (hr : 10^8 ≤ r) (hz : ‖F.position z‖ = r) (ht : 1 ≤ t)
    (y : Point 2) (hy : ‖y‖ ≤ 1) : truncated F f z r t y = f y := by
  have he : 4*hole r ≤ ‖y-F.position z‖ := by
    have hi := norm_le_norm_sub_add (F.position z) y
    rw [norm_sub_rev,hz] at hi
    unfold hole
    linarith only [hi,hr,hy]
  have hp : 0 < hole r := by unfold hole; linarith only [hr]
  simp only [truncated,field,Frame.removed,Frame.blank,Frame.position_zero,Pi.sub_apply,sub_zero,
    cut_one (zero_lt_one.trans_le ht) (hy.trans ht),cut_zero hp he,mul_zero,mul_one]

theorem fixed (hr : 10^8 ≤ r) (hz : ‖F.position z‖ = r) (hu : 1 ≤ U) (ht : 0 < t)
    (hm : 4*t ≤ 1) (flag : Bool) :
    sensor F a t 0 ω flag (truncated F f z r U) = sensor F a t 0 ω flag f := by
  cases flag
  · exact Source.Strong.local_leg ht (by rw [Frame.position_zero,norm_zero,zero_add]; exact hm)
      (near hr hz hu)
  change truncated F f z r U (F.position 0) • F.point (F.position 0) = f (F.position 0) • _
  rw [near hr hz hu _ (by rw [Frame.position_zero,norm_zero]; norm_num)]

theorem Local.charged (h : Local F S a q X l b)
    (hf : PositiveSource f A) (hu : t ∈ Icc l b) (hH : 0 ≤ H)
    (hh : Source.Cloud.Regular f (F.position 0) S.σ H b)
    (hU : 1 ≤ U) (hc : |F.correction 1 0 ω| ≤ U*a)
    (hr : 10^8 ≤ r) (hz : ‖F.position z‖ = r) (flag : Bool) :
    Charged F f z (sensor F a t 0 ω flag f) (bound S b H * U) r := by
  refine ⟨h.price hf hu hH hh hU hc flag,fun s hs => ?_⟩
  have ht := h.ready.positive.trans_le hu.1
  have hm : 4*t ≤ 1 := by linarith only [h.opening.small,hu.2,ht]
  rw [← fixed hr hz hs ht hm flag]
  refine h.price ((hf.blank F (hole r) z).removed F s 0) hu hH ?_ hU hc flag
  intro y hy
  have he := hy
  rw [Frame.position_zero,dist_zero_right] at he
  change |truncated F f z r s y - truncated F f z r s (F.position 0)| ≤ _
  rw [near hr hz hs _ (he.trans h.opening.small),near hr hz hs _ (by simp [Frame.position_zero])]
  exact hh _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end

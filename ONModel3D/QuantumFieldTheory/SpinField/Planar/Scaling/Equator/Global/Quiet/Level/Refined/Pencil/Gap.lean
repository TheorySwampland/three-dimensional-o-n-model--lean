module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The excised tip leaves a positive gap after normalizing the two disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

theorem order (ha : Small a) (hr : r ∈ widths) :
    slope a (r+delta) ≤ slope a (r-delta) := by
  have hu := (lowerPlane ha hr).angle
  have hv := (upperPlane ha hr).angle
  have hh : r-delta < r+delta := by unfold delta; linarith
  have hc : cos (r+delta) ≤ cos (r-delta) :=
    sub_nonneg.mp ((by linarith only [hh] : 0 ≤ 45/100*((r+delta)-(r-delta))).trans
      (cosine_difference hu hv hh).1)
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ r-delta by linarith only [hu.1,pi_gt_three])
    (show r+delta ≤ π/2 by linarith only [hv.2,pi_gt_three]) hh.le
  have hd : depth a (r-delta) ≤ depth a (r+delta) :=
    sqrt_le_sqrt (sub_le_sub (pow_le_pow_left₀ (by
      linarith only [hu.sin_range.1]) hs 2) le_rfl)
  exact div_le_div₀ (by linarith only [hu.cos_range.1]) hc
    (by linarith only [(ha.depth_bounds hu).1]) hd

theorem far_side (ha : Small a) (hr : r ∈ widths) (hz : z ∈ right a r) (hl : z ∉ left a r) :
    0 < inward r (stereo z) := by
  have he : slope a (r+delta) * (level a-radial r (stereo z)) < inward r (stereo z) := hz
  have hv : inward r (stereo z) ≤ slope a (r-delta) * (level a-radial r (stereo z)) :=
    not_lt.mp hl
  have h : 0 < level a-radial r (stereo z) := by
    by_contra! hn
    exact he.not_ge (hv.trans (mul_le_mul_of_nonpos_right (order ha hr) hn))
  exact (mul_pos (by linarith only [(ha.slope_bounds (upperPlane ha hr).angle).1]) h).trans he

theorem front (hz : z ∈ left a r) (ht : z ∉ top a r) :
    inward r (stereo z) ≤ -(a^11) := not_lt.mp (fun h => ht (.inr ⟨hz,h⟩))

theorem far (ha : Small a) (hr : r ∈ widths) (hw : w ∈ top a r) (hl : w ∉ left a r) :
    0 < inward r (stereo w) :=
  far_side ha hr (Or.resolve_right hw (fun h => hl h.1)) hl

theorem away (r : ℝ) (w z : ℂ) :
    inward r (stereo w)-inward r (stereo z) ≤ dist w z := by
  rw [dist_eq_norm]
  exact (le_abs_self _).trans ((inward_diff ..).trans (Strong.Chord.contract ..))

theorem buffer (ha : Small a) (ht : θ ∈ belt) (hr : r ∈ widths) :
    ∃ d : ℝ, 0 < d ∧ Cell.gap (V left a (θ,r)) (V top a (θ,r)) d := by
  let m := orbit (θ,r)
  have hp : 0 < m := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hh := ha.1
  refine ⟨a^11/m,by positivity,?_⟩
  intro z hz w hw
  have he := front ((placed ht hr).mp hz.1)
    (fun h => hz.2 (subset_closure ((placed ht hr).mpr h)))
  have hf := far ha hr ((placed ht hr).mp hw.1)
    (fun h => hw.2 (subset_closure ((placed ht hr).mpr h)))
  have hx := away r (m • w) (m • z)
  rw [dist_smul₀,Real.norm_of_nonneg hp.le,dist_comm w z] at hx
  rw [div_lt_iff₀' hp]
  unfold m at *
  linarith only [he,hf,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end

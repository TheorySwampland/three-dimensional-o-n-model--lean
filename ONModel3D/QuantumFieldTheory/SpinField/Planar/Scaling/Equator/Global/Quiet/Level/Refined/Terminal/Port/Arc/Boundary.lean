module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Arc.Model
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the center runs around a unit circle the inner radius is one
minus the thickness. The other two boundary circles are the end disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Metric Set Real Filter
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (unit unit_norm)
open Physical (thickness)
open scoped Topology

variable {θ r s t u w κ : ℝ} {z : ℂ}

namespace Arc

open Bow.Fan (score score_eq across across_sq along someCap continuous_score derivative)

theorem range (h : κ ∈ Ioo (1:ℝ) 2) : thickness κ ∈ Icc (1/3:ℝ) (1/2) := by
  have hh : 0 < κ+1 := by linarith only [h.1]
  rw [thickness]
  exact ⟨one_div_le_one_div_of_le hh (by linarith only [h.2]),
    one_div_le_one_div_of_le (by norm_num) (by linarith only [h.1])⟩

theorem sweep (ht : θ ∈ belt) (hr : r ∈ widths) (s t : ℝ) :
    Bow.upper (θ,r) θ s t = someCap (score θ θ r) s t := by
  have hκ := range (ratio_mem (z := (θ,r)) ⟨ht,hr⟩)
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hκ.1
  ext x
  apply exists_congr
  intro v
  refine and_congr_right fun _ => ?_
  rw [cap ht hr,score,Bow.Fan.power,Bow.Fan.post,center ht hr,width ht hr,one_smul,
    sub_pos,sq_lt_sq₀ dist_nonneg hp.le,mem_ball]

theorem concentric (ht : θ ∈ belt) (hr : r ∈ widths)
    (hz : score θ θ r z u = 0) (hc : across z u = 0) :
    z ∈ sphere (0:ℂ) (1-thickness (radius (θ,r))) ∪ sphere 0 (1+thickness (radius (θ,r))) := by
  have hκ := range (ratio_mem (z := (θ,r)) ⟨ht,hr⟩)
  have he := across_sq z u
  rw [hc,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rw [score_eq,center ht hr,width ht hr] at hz
  rw [mem_union,mem_sphere,mem_sphere,dist_zero_right]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ha|ha
  · rw [ha] at hz
    have hw : (‖z‖-1)^2 = (thickness (radius (θ,r)))^2 := by linarith only [hz]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with hd|hd
    · exact .inr (by linarith only [hd])
    exact .inl (by linarith only [hd])
  rw [ha] at hz
  linarith only [hz,pow_le_pow_left₀ (le_trans (by norm_num) hκ.1) hκ.2 2,
    norm_nonneg z,sq_nonneg ‖z‖]

theorem rim (ht : θ ∈ belt) (hr : r ∈ widths) (s t : ℝ) :
    let b := thickness (radius (θ,r))
    frontier (Bow.upper (θ,r) θ s t) ⊆
      (sphere (unit s) b ∪ sphere (unit t) b) ∪ (sphere 0 (1-b) ∪ sphere 0 (1+b)) := by
  intro b
  rw [sweep ht hr]
  intro x hx
  obtain ⟨v,hv,hz,hm⟩ := Bow.Fan.frontier_some (continuous_score ..) hx
  have hh : x ∈ sphere (unit v) b := by
    have hp := (range (ratio_mem (z := (θ,r)) ⟨ht,hr⟩)).1
    rw [score,Bow.Fan.power,Bow.Fan.post,center ht hr,one_smul,width ht hr] at hz
    exact mem_sphere.mpr ((sq_eq_sq₀ dist_nonneg (le_trans (by norm_num) hp)).mp
      (sub_eq_zero.mp hz).symm)
  rcases hv.1.eq_or_lt with e|ha
  · subst s
    exact .inl (.inl hh)
  rcases hv.2.eq_or_lt with e|hb
  · subst t
    exact .inl (.inr hh)
  have h : IsLocalMax (score θ θ r x) v := by
    filter_upwards [Ioo_mem_nhds ha hb] with y hy
    exact hm y (Ioo_subset_Icc_self hy)
  have hd := h.hasDerivAt_eq_zero (derivative θ θ r x v)
  rw [center ht hr] at hd
  exact .inr (concentric ht hr hz (by linarith only [hd]))

end Arc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end

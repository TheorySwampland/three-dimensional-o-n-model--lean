module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Cosine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Sandwich the actual swept tube between two polar graphs in the
chart of the first centre. The margin is uniform over the patch and
can be made arbitrarily small compared with the arc length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner.Shape (region Room Fits)
open Corner.Angular (denom)

variable {c : ℝ}

theorem local_room : Room (1/4) 1 (49/100) (52/100) :=
  ⟨⟨by norm_num,by norm_num,by linarith only [pi_gt_three]⟩,by norm_num,by norm_num⟩

def bump (θ : ℝ) : C(Circle, ℝ) :=
  ⟨fun p => max (velocity θ p) 0,by unfold velocity; fun_prop⟩

def piece (θ r h c : ℝ) : Set ℂ :=
  region (1/4) 1 r (h • (bump θ + ContinuousMap.const Circle c))

theorem bump_range (θ : ℝ) (p : Circle) : bump θ p ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right ..,max_le (abs_le.mp (velocity_le θ p)).2 zero_le_one⟩

theorem piece_fits (θ : ℝ) (hr : r ∈ widths) (hh : 0 < h) (hl : h ≤ 1/10) (hc : |c| ≤ 1) :
    Fits (1/4) 1 r (h • (bump θ + ContinuousMap.const Circle c)) := by
  intro p
  have hm : bump θ p + c ∈ Icc (-1:ℝ) 2 :=
    ⟨by linarith only [(bump_range θ p).1,(abs_le.mp hc).1],
      by linarith only [(bump_range θ p).2,(abs_le.mp hc).2]⟩
  change r + h*(bump θ p+c) ∈ Icc (1/4:ℝ) 1
  exact ⟨by linarith only [hr.1,hl,mul_le_mul_of_nonneg_left hm.1 hh.le],
    by linarith only [hr.2,hl,mul_le_mul_of_nonneg_left hm.2 hh.le]⟩

theorem piece_closure (θ r h c : ℝ) :
    closure (piece θ r h c) ⊆ closedBall 0 (radius 1) :=
  closure_minimal ((local_room.region_subset _ _).trans ball_subset_closedBall) isClosed_closedBall

theorem Short.inner (l : Short ε h) (ht : θ ∈ belt) (hr : r ∈ widths) :
    center (axis θ) '' piece θ r h (-ε) ⊆ tube θ r h := by
  rintro _ ⟨w,hw,rfl⟩
  have hw' := mem_closedBall_zero_iff.mp (piece_closure θ r h (-ε) (subset_closure hw))
  have hc := center_regular ht hw'
  have hd : 2 + axis θ * center (axis θ) w ≠ 0 := by
    simpa only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] using inverse_pole hc
  have hv := piece_fits θ hr l.length l.bound (show |-ε| ≤ 1 by
    rw [abs_neg,abs_of_pos l.pos]; exact l.unit)
  have hp : angle w < r+h*(max (velocity θ (direction w)) 0-ε) := by
    rw [sub_eq_add_neg]
    exact hv.mem.mp hw
  obtain ⟨s,hs,he⟩ := l.inside hr (angle_range w) (velocity_le _ _) hp
  have hn := near ht hd (show |s| ≤ h by rw [abs_of_nonneg hs.1]; exact hs.2) l.one
  dsimp only at hn
  rw [center_inverse hc] at hn
  exact (mem_tube ht hr).mpr ⟨s,hs,by linarith only [he,(abs_le.mp hn).1]⟩

theorem Short.outer (l : Short ε h) (ht : θ ∈ belt) (hr : r ∈ widths) :
    tube θ r h ⊆ center (axis θ) '' piece θ r h ε := by
  intro z hz
  have hd := tube_regular ht hr l.bound hz
  have hc : 2-(-axis θ:ℝ)*z ≠ 0 := by rwa [Complex.ofReal_neg,neg_mul,sub_neg_eq_add]
  refine ⟨center (-axis θ) z,?_,by simpa only [neg_neg] using center_inverse hc⟩
  obtain ⟨s,hs,hz⟩ := (mem_tube ht hr).mp hz
  have hn := near ht hd (show |s| ≤ h by rw [abs_of_nonneg hs.1]; exact hs.2) l.one
  have hp := piece_fits θ hr l.length l.bound (show |ε| ≤ 1 by rw [abs_of_pos l.pos]; exact l.unit)
  refine hp.mem.mpr (l.outside hr (angle_range _) (velocity_le _ _) hs ?_)
  dsimp only at hn
  linarith only [hz,(abs_le.mp hn).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

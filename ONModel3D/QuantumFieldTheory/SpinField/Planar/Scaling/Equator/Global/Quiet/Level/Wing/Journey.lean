module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both ends of a moving chamber satisfy the same arm conditions.
Take a short common duration to ensure that the moving contact
stays strictly between the initial cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Metric Biarc
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

structure Journey (f : Frame) (p : ℝ × ℝ) (w l : ℝ) : Prop where
  north : f.base = Biarc.north
  direction : f.normal = triple 0 1 0
  size : w ∈ Ioc (0:ℝ) (1/10^80)
  launch : p ∈ Biarc.launch
  time : l ∈ Ioc (0:ℝ) (1/10^16)

namespace Journey

variable {f k j : Frame} {p : ℝ × ℝ} {w l : ℝ} {z : ℂ} (h : Journey f p w l)

def old (f : Frame) (p : ℝ × ℝ) (w : ℝ) := f.chamber p w 0
def fresh (f : Frame) (p : ℝ × ℝ) (w l : ℝ) := f.chamber p w l

theorem zero_time : (0:ℝ) ∈ Biarc.small := ⟨le_rfl,by norm_num⟩

theorem heading_zero (f : Frame) (hp : p ∈ Biarc.launch) (w : ℝ) :
    f.heading p w 0 = f.tangent := by
  rw [Frame.heading,f.upright_start hp,f.contact_start hp,Frame.tangent]

include h

theorem radius : w ∈ Biarc.small := ⟨h.size.1.le,by linarith only [h.size.2]⟩
theorem duration : l ∈ Biarc.small := ⟨h.time.1.le,by linarith only [h.time.2]⟩

theorem mono : old f p w ⊆ fresh f p w l :=
  f.chamber_mono h.launch h.radius zero_time h.duration h.time.1.le

theorem old_open : IsOpen (old f p w) := f.chamber_open h.launch h.radius zero_time
theorem new_open : IsOpen (fresh f p w l) := f.chamber_open h.launch h.radius h.duration

theorem bound : Bornology.IsBounded (fresh f p w l) := by
  have hf : -(3/4:ℝ) ≤ f.base 0 := by rw [h.north]; change -(3/4:ℝ) ≤ 1; norm_num
  exact (f.disk_bounded hf (show w ≤ 1/100 by linarith only [h.size.2])).subset inter_subset_left

theorem old_mem (hz : z ∈ f.disk w) :
    z ∈ old f p w ↔ 0 < f.depth p (stereo z) := by
  rw [old,Frame.chamber,mem_inter_iff,and_iff_right hz,mem_ofPred_eq,Frame.travel,
    heading_zero f h.launch,Frame.depth,clock_zero,
    f.gain_eq h.launch.1 h.radius (by norm_num : (-1:ℝ)^2 = 1) (stereo_unit z),
    f.gain_eq h.launch.2.1 h.radius (by norm_num : (1:ℝ)^2 = 1) (stereo_unit z)]
  simp only [zero_mul,add_zero]

theorem drift (z : ℂ) :
    |⟪f.heading p w l,stereo z⟫ - coord f (stereo z)| ≤ w/10^8 := by
  have hi := abs_real_inner_le_norm (f.heading p w l-f.tangent) (stereo z)
  rw [inner_sub_left,stereo_unit,mul_one] at hi
  refine hi.trans ?_
  have hh : ‖f.heading p w l-f.tangent‖ ≤ 181*l*w :=
    f.tangent_bound h.launch h.radius h.duration
  linarith only [hh,mul_le_mul_of_nonneg_right h.time.2 h.size.1.le,h.size.1]

theorem left (hk : End f k p.1 w (-1)) :
    Arm f k p.1 (pair w l p).1 w (-1) (old f p w) (fresh f p w l) := by
  refine ⟨hk,(pair_bounds h.launch h.radius h.duration).1,
    show p.1 < p.1+l by linarith only [h.time.1],inter_subset_left,?_,?_⟩
  · intro z hz ht
    have hh : ⟪f.tangent,stereo z⟫ ≤ 0 := by
      unfold coord at ht
      linarith only [ht,h.size.1]
    rw [h.old_mem hz,Frame.depth,ite_eq_left hh,hk.score]
  intro z hz ht
  have hh : ⟪f.heading p w l,stereo z⟫ ≤ 0 :=
    by linarith only [ht,h.size.1,(abs_le.mp (h.drift z)).2]
  rw [fresh,Frame.chamber,mem_inter_iff,and_iff_right hz,mem_ofPred_eq,Frame.travel,
    ite_eq_left hh,hk.gain,pair]

theorem right (hj : End f j p.2 w 1) :
    Arm f j p.2 (pair w l p).2 w 1 (old f p w) (fresh f p w l) := by
  refine ⟨hj,(pair_bounds h.launch h.radius h.duration).2,
    show p.2 < p.2+clock p w l by linarith only [h.time.1,
      (clock_bounds h.launch h.radius h.duration).1],inter_subset_left,?_,?_⟩
  · intro z hz ht
    have hh : 0 < ⟪f.tangent,stereo z⟫ := by
      unfold coord at ht
      linarith only [ht,h.size.1]
    rw [h.old_mem hz,Frame.depth,ite_eq_right hh.not_ge,hj.score]
  intro z hz ht
  have hh : 0 < ⟪f.heading p w l,stereo z⟫ :=
    by linarith only [ht,h.size.1,(abs_le.mp (h.drift z)).1]
  rw [fresh,Frame.chamber,mem_inter_iff,and_iff_right hz,mem_ofPred_eq,Frame.travel,
    ite_eq_right hh.not_ge,hj.gain,pair]

theorem ends :
    ∃ k j, Arm f k p.1 (pair w l p).1 w (-1) (old f p w) (fresh f p w l) ∧
      Arm f j p.2 (pair w l p).2 w 1 (old f p w) (fresh f p w l) := by
  obtain ⟨k,hk⟩ := choose_end f h.launch.1 (by norm_num : (-1:ℝ)^2 = 1) h.size
  obtain ⟨j,hj⟩ := choose_end f h.launch.2.1 (one_pow 2) h.size
  exact ⟨k,j,h.left hk,h.right hj⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

theorem seams (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) :
    Seam (planeNet G.net) (frontier (old f p w)) ∧
    Seam (planeNet G.net) (frontier (fresh f p w l)) := by
  have hi (t : ℝ) (ht : t ∈ Biarc.small) : Seam (planeNet G.net) (frontier (f.chamber p w t)) := by
    rw [f.chamber_eq h.launch h.radius ht]
    exact rim_inter m (f.disk_rim m hr w) (Frame.cut_rim m hr _ _ _)
  exact ⟨hi _ zero_time,hi _ h.duration⟩

end Journey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end

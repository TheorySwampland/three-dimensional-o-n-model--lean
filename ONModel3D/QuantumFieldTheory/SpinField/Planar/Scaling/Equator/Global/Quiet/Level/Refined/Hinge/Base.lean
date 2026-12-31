module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Guide
import Mathlib.Tactic.Linarith

/-! The central cap is the zero-tilt limit of the increasing tangent disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

def base (θ : ℝ) := Bow.Fan.size θ 0

private theorem base_limit (ht : θ ∈ belt) (hr : r ∈ widths) :
    Tendsto (fun d : ℝ => Bow.Fan.size θ d r) (𝓝[>] 0) (𝓝 (base θ r)) := by
  have hp : 0 < sin θ * (cos r + cos 0) :=
    mul_pos (Latitude.sin_pos_belt ht) (by rw [cos_zero]; linarith only [Aim.cos_width hr])
  unfold base Bow.Fan.size Bow.Fan.scale
  exact (((tendsto_const_nhds.div ((tendsto_const_nhds.mul
    (tendsto_const_nhds.add (continuous_cos.tendsto (0:ℝ))))) hp.ne').mul_const
      (sin r))).mono_left nhdsWithin_le_nhds

theorem base_disk (ht : θ ∈ belt) (hr : r ∈ widths) :
    Bow.cap (θ,r) 0 0 = ball 0 (base θ r) := by
  have hz : (Aim.mark 0 0).Safe := by change -(1/16:ℝ) ≤ cos 0; norm_num
  rw [← Aim.mark_cut,Aim.cut_eq hz ht hr,
    show (Aim.mark 0 0).w = 0 by apply Complex.ext <;> simp [Aim.mark],smul_zero]
  rfl

theorem base_range (ht : θ ∈ belt) (hr : r ∈ widths) :
    base θ r ∈ Icc (9/100) (1/3) := by
  apply isClosed_Icc.mem_of_tendsto (base_limit ht hr)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1000)] with d hd
  exact (Data.mk ht hd hr).range

theorem base_advance (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    base θ s - base θ r ∈ Icc ((s-r)/10) (s-r) := by
  apply isClosed_Icc.mem_of_tendsto ((base_limit ht hs).sub (base_limit ht hr))
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1000)] with d hd
  exact (Data.mk ht hd hr).increase ⟨ht,hd,hs⟩ he

theorem base_growing (ht : θ ∈ belt) : Growing (base θ) := by
  have h₀ (r s : ℝ) (hr : r ∈ widths) (hs : s ∈ widths) (he : r ≤ s) :
      dist (base θ r) (base θ s) ≤ 20*|r-s| := by
    rcases he.eq_or_lt with rfl|he
    · simp
    have ha := base_advance ht hr hs he
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr he),abs_of_neg (by linarith only [ha.1,he] :
      base θ r - base θ s < 0)]
    linarith only [ha.2,he]
  constructor
  · intro r hr s hs
    rcases le_total r s with h|h
    · exact h₀ _ _ hr hs h
    rw [dist_comm,abs_sub_comm]
    exact h₀ _ _ hs hr h
  · intro r hr
    exact ⟨(by norm_num : (2:ℝ)/25 ≤ 9/100).trans (base_range ht hr).1,
      (base_range ht hr).2.trans (by norm_num)⟩
  intro r hr s hs he
  linarith only [(base_advance ht hr hs he).1,he]

theorem base_sheet (ht : θ ∈ belt) : Sheet (fun r => Bow.cap (θ,r) 0 0) := by
  have hp {r : ℝ} (hr : r ∈ widths) : 0 < base θ r :=
    lt_of_lt_of_le (by norm_num) (base_range ht hr).1
  constructor
  · intro r hr
    rw [base_disk ht hr]
    exact isOpen_ball
  · intro r hr
    rw [base_disk ht hr]
    exact ball_subset_ball ((base_range ht hr).2.trans (by norm_num))
  · intro r hr
    rw [base_disk ht hr]
    exact Transverse.Circles.ball _ (hp hr)
  · intro r hr s hs he
    rw [base_disk ht hr,base_disk ht hs]
    exact closure_ball_subset_closedBall.trans
      (closedBall_subset_ball ((base_growing ht).strict hr hs he))
  intro r hr x hx a ha
  rw [base_disk ht hr,mem_ball_zero_iff] at hx ⊢
  rw [norm_smul,Real.norm_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end

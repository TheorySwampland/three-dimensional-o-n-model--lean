module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The starting and ending stages and the opposite receiver all lie
in the same planar chart with uniform angular margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)
open scoped Pointwise RealInnerProductSpace

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z y : ℂ}
    {A B : Set ℂ}

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem patch_bound {d : ℝ} (hr : r ∈ widths) (hd : |d| ≤ b) :
    Stack.K g r d ⊆ ball (g.center r) (g.radius r + 1/1000) := by
  have hv := Stack.sites h.move h.wide hr
  have hp := hv.pos
  have hn := Stack.normal_unit hp hv.start
  have ht : Stack.size g r d ≤ g.radius r + |d| := by
    rw [Stack.size,Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [sq_abs d,mul_nonneg hp.le (abs_nonneg d)]⟩
  have hi : dist (Stack.axis g r d) (g.center r) = |d| := by
    rw [Stack.axis,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  intro z hz
  exact (dist_triangle z (Stack.axis g r d) (g.center r)).trans_lt
    (by linarith only [mem_ball.mp hz,hi,ht,h.thin,h.chord.2,hd])

theorem enclosing (hr : r ∈ widths) :
    Stack.last g r b U ∪ probe g r b U ⊆ ball (g.center r) (g.radius r+1/1000) := by
  refine union_subset (union_subset (h.patch_bound hr (abs_of_pos h.active).le) ?_) ?_
  · exact inter_subset_left.trans (ball_subset_ball (le_add_of_nonneg_right (by norm_num)))
  refine Subset.trans ?_ (h.patch_bound (d := -b) hr (by rw [abs_neg,abs_of_pos h.active]))
  exact sdiff_subset.trans (ball_subset_ball (sqrt_le_sqrt (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (neg_nonpos.mpr h.active.le)) h.lower.le))))

theorem draw_safe (hr : r ∈ widths) (hw : w ∈ widths)
    (ha : A ⊆ Stack.last g r b U ∪ probe g r b U) :
    Stack.Rigid.Safe ((Q r).trans (Stack.Guide.turn w)) (orbit (θ,r) • A) :=
  (h.guide hr hw).1.mono ((smul_set_subset_smul_set_iff₀
    (orbit_pos (z := (θ,r)) ⟨h.tilt,hr⟩).ne').mpr (ha.trans (h.enclosing hr)))

theorem draw_open (hr : r ∈ widths) (hw : w ∈ widths)
    (ha : A ⊆ Stack.last g r b U ∪ probe g r b U) (ho : IsOpen A) :
    IsOpen (draw θ Q w r A) :=
  (h.draw_safe hr hw ha).open_set (ho.smul₀ (orbit_pos (z := (θ,r)) ⟨h.tilt,hr⟩).ne')

theorem draw_bounded (hr : r ∈ widths) (hw : w ∈ widths)
    (ha : A ⊆ Stack.last g r b U ∪ probe g r b U) :
    Bornology.IsBounded (draw θ Q w r A) := by
  have hb := (isBounded_ball.subset (ha.trans (h.enclosing hr))).smul₀ (orbit (θ,r))
  obtain ⟨f,hf⟩ := (h.draw_safe hr hw ha).chart hb
  rw [draw,hf.image Subset.rfl]
  exact hf.bounded

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Assign a fixed fourth-power budget to the cells of a source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Source.Lattice (siteAt site_measurable)

namespace Mixture


def fee (z : Site) := ((1+‖z‖)^4)⁻¹

theorem fee_pos (z : Site) : 0 < fee z := by unfold fee; positivity

theorem fee_sum (n : ℕ) : (∑ z ∈ box n, fee z) ≤ 53 - 52/((n:ℝ)+1) := by
  induction n with
  | zero =>
    have h : box 0 = {0} := by ext u; simp [mem_box_norm]
    norm_num [h,fee]
  | succ r ih =>
    have hcard : ((box (r+1) \ box r).card : ℝ) ≤ 26 * (r+1:ℝ)^2 := by
      rw [card_sdiff_of_subset (Pressure.box_succ r),
        Nat.cast_sub (Finset.card_le_card (Pressure.box_succ r)),Pressure.box_card,Pressure.box_card]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have he (z) (hz : z ∈ box (r+1) \ box r) : fee z ≤ (((r:ℝ)+1)^4)⁻¹ := by
      have ht := lt_of_not_ge (mt mem_box_norm.mpr (mem_sdiff.mp hz).2)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
    rw [← sum_sdiff (Pressure.box_succ r)]
    refine (add_le_add ((sum_le_card_nsmul _ _ _ he).trans (c := 26*((r:ℝ)+1)^2*(((r:ℝ)+1)^4)⁻¹) ?_) ih).trans ?_
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

def frame (F : Frame) : Frame := {F with t := log 4}

theorem offset (F : Frame) (y : Point 2) :
    dist ((frame F).position (siteAt (frame F) y)) y ≤ 1/4 := by
  refine ((frame F).position_dist y).trans_eq ?_
  simp [frame,exp_neg,exp_log,one_div]

theorem cell_norm (F : Frame) (y : Point 2) : ‖siteAt (frame F) y‖ ≤ 4*‖y‖ + 1 := by
  have hd := dist_triangle ((frame F).position (siteAt (frame F) y)) y 0
  rw [dist_zero_right,dist_zero_right,Frame.position_norm,
    show exp (frame F).t = 4 from exp_log (by norm_num)] at hd
  linarith only [hd,offset F y]

end Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end

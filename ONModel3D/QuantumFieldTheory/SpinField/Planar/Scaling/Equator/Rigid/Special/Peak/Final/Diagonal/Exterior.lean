module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Close
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound each of the two remote observations directly.
No Hölder estimate is used outside the comparison annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

namespace Comparison

variable (p : Comparison F w t s n v τ δ ε h B G H K)
include p

theorem far (hy : exp (n/8) ≤ ‖y‖) (hc : ‖y+c‖ ≤ h) :
    |observed F w t s c y - leg F w t s 0 y| ≤
      farLoss B G H n δ * weight τ δ y := by
  have hn := p.range.wide
  have hh := hc.trans p.radius.2
  have hi := norm_sub_le (y+c) c
  rw [add_sub_cancel_right] at hi
  have hl : exp (n/16) ≤ ‖c‖ := by
    have hm : 2 ≤ exp (n/16) := by linarith only [add_one_le_exp (n/16),hn]
    rw [show n/8 = n/16+n/16 by ring,exp_add] at hy
    nlinarith only [hy,hi,hh,hm]
  have he : 4 ≤ ‖y‖ := by linarith only [hn,hy,add_one_le_exp (n/8)]
  have h₀ := remote p.constant p.range.time.1 p.range.positive p.start p.volume p.hole
    p.distant p.positive he hh hl
  have h₁ := compare_tail (show δ ∈ Ioc (0:ℝ) 1 from
    ⟨p.far_power.1,p.far_power.2.trans (by norm_num)⟩) p.power hh hy τ
  have h₂ := compare_origin p.far_power hy τ
  have h₃ := p.narrow.decay y (by linarith only [he])
  have hb := zero_le_one.trans p.constant.price.1
  refine (abs_sub ..).trans ((add_le_add (h₀.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ p.positive) (pow_nonneg hb _)))
    (h₃.trans (mul_le_mul_of_nonneg_left h₂ p.narrow.positive))).trans_eq ?_)
  unfold farLoss
  ring

theorem one_side (hy : y ≠ 0) (hc : ‖y+c‖ ≤ h) (hm : mask n t s y ≠ 1) :
    |observed F w t s c y - leg F w t s 0 y| ≤
      price w.u n τ δ h B G H K * weight τ δ y := by
  have hw := (Diagonal.positive τ δ y).le
  by_cases hu : ‖y‖ ≤ exp (-(n/8))
  · have hi := p.translated hy (hu.trans (exp_le_exp.mpr
      (by linarith only [p.range.wide] : -(n/8) ≤ 2*n))) hc
    refine (abs_sub_le _ (leg F w t s (-y) y) _).trans
      ((add_le_add hi (p.near hy hu)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p.far_price) hw
  have hh : exp (n/8) ≤ ‖y‖ := le_of_not_ge fun h => hm (p.range.active (le_of_not_ge hu) h)
  exact (p.far hh hc).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg p.sensor_price p.center_price)) hw)

end Comparison

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

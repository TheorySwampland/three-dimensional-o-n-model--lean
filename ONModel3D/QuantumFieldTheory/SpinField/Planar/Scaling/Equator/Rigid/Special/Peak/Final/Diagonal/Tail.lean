module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed fraction of the far power is integrable
over the whole leg. The remaining fraction pays for the part
outside the region where both spherical gates equal one. -/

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

theorem compare_tail (hd : δ ∈ Ioc (0:ℝ) 1) (hδ : 2*δ ≤ ε)
    (hc : ‖y+c‖ ≤ 1) (hy : exp (n/8) ≤ ‖y‖) (τ : ℝ) :
    (1+‖c‖)^(-3-ε) ≤ 16*exp (-(δ*n/8))*weight τ δ y := by
  have hi := norm_sub_le (y+c) c
  rw [add_sub_cancel_right] at hi
  have hu : 1+‖y‖ ≤ 2*(1+‖c‖) := by linarith only [hc,hi,norm_nonneg c]
  have hp : 0 < 1+‖c‖ := by positivity
  have hq : 0 < 1+‖y‖ := by positivity
  have hs := hd.1
  have hv : (1+‖c‖)^(-δ) ≤ exp (-(δ*n/8)) := by
    refine (rpow_le_rpow_of_nonpos (exp_pos (n/8))
      (by linarith only [hy,hi,hc]) (neg_nonpos.mpr hs.le)).trans_eq ?_
    rw [← exp_mul,show n/8*(-δ) = -(δ*n/8) by ring]
  have ht : (1+‖c‖)^(-(3+δ)) ≤ 16*weight τ δ y := by
    have hl := rpow_le_rpow hq.le hu (show 0 ≤ 3+δ by positivity)
    rw [mul_rpow zero_le_two hp.le] at hl
    have hh : (2:ℝ)^(3+δ) ≤ 16 :=
      (rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hd.2] : 3+δ ≤ 4)).trans
        (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_le τ δ y) (by norm_num : (0:ℝ) ≤ 16))
    rw [tail,rpow_neg hp.le,rpow_neg hq.le,← one_div,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hl.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg c))
    (show -3-ε ≤ -δ + -(3+δ) by linarith only [hδ])).trans ?_
  rw [rpow_add hp]
  exact (mul_le_mul hv ht (by positivity) (exp_pos _).le).trans_eq (by ring)

theorem compare_origin (hd : δ ∈ Ioc (0:ℝ) (1/2))
    (hy : exp (n/8) ≤ ‖y‖) (τ : ℝ) :
    chartDecay y ≤ exp (-(δ*n/8))*weight τ δ y := by
  have hi : 0 < 1+‖y‖ := by positivity
  have hs := hd.1
  have hv : (1+‖y‖)^(-δ) ≤ exp (-(δ*n/8)) := by
    refine (rpow_le_rpow_of_nonpos (exp_pos (n/8))
      (hy.trans (le_add_of_nonneg_left zero_le_one)) (neg_nonpos.mpr hs.le)).trans_eq ?_
    rw [← exp_mul,show n/8*(-δ) = -(δ*n/8) by ring]
  refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg y))
    (show -(17/4:ℝ) ≤ -δ + -(3+δ) by linarith only [hd.2])).trans ?_
  rw [rpow_add hi]
  exact mul_le_mul hv (tail_le ..) (by positivity) (exp_pos _).le

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

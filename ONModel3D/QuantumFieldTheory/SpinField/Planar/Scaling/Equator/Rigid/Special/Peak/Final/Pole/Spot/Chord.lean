module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chord remains comparable under perturbations measured in units of one plus distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}


def chordLog (s : ℝ) (x : Point 2) := log (chord s x)

theorem chord_D (s : ℝ) (x : Point 2) : chord s x = D s x := by
  rw [chord,D,Source.Motion.Q,Source.quadratic,mul_div_assoc]

theorem place (h : Optics.Range E s) : Optics.At E s 0 0 := by
  refine ⟨h,le_rfl,?_,by rw [norm_zero]; exact zero_le_one.trans h.one⟩
  rw [exp_zero]
  exact one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one) (one_le_pow₀ h.one)

theorem chordLog_eq (s : ℝ) (x : Point 2) :
    chordLog s x = Single.length 0 s 0 x := by
  rw [chordLog,chord_D,Single.length,neg_zero,exp_zero,add_zero,one_smul,zero_add]

theorem chordLog_change (g : Optics.Range E s) (x y : Point 2) :
    |chordLog s y - chordLog s x| ≤ 2*E*‖y-x‖ := by
  rw [chordLog_eq,chordLog_eq]
  exact (place g).length_spatial ..

theorem segment (g : Optics.Range E s) (hy : 1+‖x‖ ≤ 2*(1+‖y‖)) :
    (1+‖x‖)^2 ≤ Optics.cost (4*E) * exp (chordLog s y) := by
  refine (pow_le_pow_left₀ (by positivity) hy 2).trans ?_
  rw [mul_pow,chordLog_eq]
  refine (mul_le_mul_of_nonneg_left ((place g).radius y) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have he := g.one
  have hp := zero_lt_one.trans_le he
  unfold Optics.cost
  linarith only [he,sq_nonneg (E-1),show 0 ≤ E*(exp 1*E^3) by positivity]

theorem decay (x : Point 2) : chartDecay x * (1+‖x‖) ≤ ((1+‖x‖)^3)⁻¹ := by
  have hp : 0 < 1+‖x‖ := by positivity
  rw [chartDecay,← rpow_add_one hp.ne',← rpow_natCast,← rpow_neg hp.le]
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg x)) (by norm_num)

theorem near (hd : d ≤ 1/2) (hy : ‖y-x‖ ≤ d*(1+‖x‖)) :
    1+‖x‖ ≤ 2*(1+‖y‖) ∧ 1+‖y‖ ≤ 2*(1+‖x‖) := by
  have hh := hy.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  constructor <;> linarith only [hh,(abs_le.mp (abs_norm_sub_norm_le y x)).1,
    (abs_le.mp (abs_norm_sub_norm_le y x)).2,norm_nonneg x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end

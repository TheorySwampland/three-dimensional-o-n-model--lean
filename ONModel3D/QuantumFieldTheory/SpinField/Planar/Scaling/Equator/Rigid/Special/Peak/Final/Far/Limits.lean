module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the squared observation radius to cover the displaced lattice mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

variable {v₀ w₀ : Point 2}

namespace Location

variable (h : Location F z v₀ w₀ R)
include h

theorem bound (hd : d ≤ 1/32) (hM : 0 ≤ M) (hL : 18 ≤ exp (d*M))
    (hy : ‖w₀‖ ≤ 16*exp (d*M)) (hR : 1 ≤ R) :
    R ≤ 4*exp (2*d*M) ∧ 8*log R ≤ M/2 := by
  have hi := (abs_norm_sub_norm_le ..).trans h.small
  rw [h.distance] at hi
  have he : R ≤ exp (2*d*M) := by
    rw [show 2*d*M = d*M+d*M by ring,exp_add]
    nlinarith only [hL,hy,(abs_le.mp hi).1]
  have hh := log_le_log (zero_lt_one.trans_le hR) he
  rw [log_exp] at hh
  exact ⟨he.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num)),
    by linarith only [hh,mul_le_mul_of_nonneg_right hd hM]⟩

theorem scale (hm : 1 ≤ m) (hy : exp (4000*m) ≤ ‖w₀‖) :
    exp (2*m) ≤ R^(1/1000:ℝ) := by
  have hh := rpow_le_rpow (exp_pos _).le (h.radius hm hy) (by norm_num : (0:ℝ) ≤ 1/1000)
  rw [← exp_mul,show 2000*m*(1/1000) = 2*m by ring] at hh
  exact hh

theorem finish (ha : 0 < a) (hm : 1 ≤ m) (hR : 4 ≤ R) {u : ℝ}
    (he : |u| ≤ R^(-(25/8:ℝ))) :
    |a*u| ≤ a*4000*exp (4000*m)*(1+‖w₀‖)^(-3-(1/8:ℝ)) := by
  rw [abs_mul,abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_left (he.trans (h.tail hR)) ha.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith only [hm]))) (by positivity)

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end

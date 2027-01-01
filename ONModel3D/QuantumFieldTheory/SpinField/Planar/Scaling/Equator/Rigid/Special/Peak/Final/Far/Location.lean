module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the off-grid sensor at a nearby lattice site without changing its displacement. -/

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

structure Location (F : Frame) (z : Site) (x y : Point 2) (R : ℝ) : Prop where
  distance : ‖F.position z‖ = R
  offset : ‖x + F.position z‖ ≤ F.ρ
  small : ‖y - F.position z‖ ≤ 2

theorem locate (hρ : F.ρ ≤ 1) (hf : 1 ≤ F.ρ * exp F.t)
    (hx : ‖v₀+w₀‖ ≤ 1) : ∃ z R, Location F z v₀ w₀ R := by
  let j := Lattice.siteAt F (-v₀)
  have he : ‖v₀ + F.position j‖ ≤ F.ρ := by
    have hi : exp (-F.t) ≤ F.ρ := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      exact hf
    rw [add_comm v₀,← sub_neg_eq_add,← dist_eq_norm]
    exact (F.position_dist _).trans hi
  refine ⟨j,_,rfl,he,?_⟩
  rw [show w₀ - F.position j = (v₀+w₀)-(v₀+F.position j) by abel]
  exact (norm_sub_le ..).trans (by linarith only [he,hρ,hx])

namespace Location

variable (h : Location F z v₀ w₀ R)
include h

theorem radius (hm : 1 ≤ m) (hy : exp (4000*m) ≤ ‖w₀‖) : exp (2000*m) ≤ R := by
  have hi := (abs_norm_sub_norm_le ..).trans h.small
  rw [h.distance] at hi
  have he := add_one_le_exp (2000*m)
  have hn : 2 ≤ exp (2000*m) := by linarith only [hm,he]
  rw [show 4000*m = 2000*m + 2000*m by ring,exp_add] at hy
  nlinarith only [hy,(abs_le.mp hi).2,hn]

theorem tail (hR : 4 ≤ R) :
    R^(-(25/8:ℝ)) ≤ 4000*(1+‖w₀‖)^(-3-(1/8:ℝ)) := by
  have hp : 0 < R := by linarith only [hR]
  have hi := (abs_norm_sub_norm_le ..).trans h.small
  rw [h.distance] at hi
  have hu : 1+‖w₀‖ ≤ 2*R := by linarith only [hR,(abs_le.mp hi).2]
  have hs := rpow_le_rpow_of_nonpos (by positivity) hu (by norm_num : -(25/8:ℝ) ≤ 0)
  rw [mul_rpow (by norm_num) hp.le,rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_inv_mul,
    div_le_iff₀' (by positivity)] at hs
  have hb : (2:ℝ)^(25/8:ℝ) ≤ 4000 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (25/8:ℝ) ≤ 4)).trans (by norm_num)
  rw [show -3-(1/8:ℝ) = -(25/8) by norm_num]
  exact hs.trans (mul_le_mul_of_nonneg_right hb (by positivity))

end Location

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end

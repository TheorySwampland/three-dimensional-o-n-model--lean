module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The retained local moment and one shield rate suffice for
clipping in every fixed chart, independent of the initial law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable {H C d : ℝ} {k j : ℕ}

theorem threshold (hH : 1 ≤ H) (hC : H ≤ C) (hd : 0 < d) (hk : 4 ≤ k) (j ℓ R : ℕ) :
    H / exp (d*(3*ℓ:ℕ))^k ≤ exp (d*(3*ℓ:ℕ)) * errors j C d ℓ R := by
  have h₀ := zero_le_one.trans hH
  have hm : 1 ≤ exp (d*(3*ℓ:ℕ)) := Real.one_le_exp (by positivity)
  have hn := pow_le_pow_right₀ hm hk
  have hc : H ≤ C*(1+(R:ℝ))^j :=
    hC.trans (le_mul_of_one_le_right (h₀.trans hC) (one_le_pow₀ (by simp)))
  refine (div_le_div_of_nonneg_left h₀ (by positivity) hn).trans ?_
  have he : exp (d*(3*ℓ:ℕ))*exp (-(15*d*ℓ)) = (exp (d*(3*ℓ:ℕ))^4)⁻¹ := by
    rw [← Real.exp_add,← Real.exp_natCast_mul,← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [errors,mul_left_comm,he,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem clearance (R m ℓ t : ℕ) (ht : t ≤ ℓ) (h : ℓ ≤ R) :
    combine (2*R) m + t ≤ combine (3*R) m := by
  have h₁ := le_mul_of_one_le_right (Nat.zero_le R) (Block.width_pos m)
  unfold combine
  rw [mul_assoc,mul_assoc 3]
  omega

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end

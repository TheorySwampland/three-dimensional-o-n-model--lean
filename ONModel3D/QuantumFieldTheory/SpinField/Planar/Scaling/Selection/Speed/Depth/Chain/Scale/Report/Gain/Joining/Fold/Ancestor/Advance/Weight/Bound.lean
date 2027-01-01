module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Time.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Enlarge the weight bound to the full parent box and the entire time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Weight

open Real (exp)

open Recovery.Layer.Band.Tree (combine)
open Marginal.Series (scale)
open Meet.Green (discount)

theorem bound {V γ : ℝ} (hV : 0 < V) (hγ : 0 < γ) (d m M R : ℕ)
    {z i t n : ℕ} (hz : z ≤ 1) (hi : i ≤ t) (hn : n ≤ combine M m) :
    V*(1+(n:ℝ))^d*discount (scale γ 1) ((↑(R+z+i):ℤ)-R) ≤
      Time.factor (max 1 V) d m * exp γ * (1+(M:ℝ))^(1+d) * exp (γ*t) := by
  have hp := Time.shifted_bound V hγ 1 d m M R hz hi
  have h₀ := Time.shifted_price (le_max_left (1:ℝ) V) (le_refl (1:ℝ)) hγ
    zero_lt_one 1 d m M t
  simp only [pow_one,one_mul,mul_one] at h₀
  refine le_trans (b := V*(1+(combine M m:ℝ))^d*discount (scale γ 1) ((↑(R+z+i):ℤ)-R)) ?_ ?_
  · refine mul_le_mul_of_nonneg_right ?_ (Meet.Green.discount_pos ..).le
    gcongr
  refine hp.trans (le_trans ?_ h₀)
  exact le_mul_of_one_le_left (zero_le_one.trans (Time.one (le_max_left ..) hγ ..))
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Weight
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Time.Price
import Mathlib.Tactic.Ring

/-! Pay for the one-step offset once, independently of the segment length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Time

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Marginal.Series (scale scale_pos discount_power)
open Meet.Green (discount discount_one)
open scoped Classical

theorem shifted_bound (V : ℝ) {γ : ℝ} (hγ : 0 < γ) (a d m M R : ℕ)
    {z j t : ℕ} (hz : z ≤ 1) (hj : j ≤ t) :
    V*(1+(combine M m:ℝ))^d*discount (scale γ a) ((↑(R+z+j):ℤ)-R) ≤
      rate (max 1 V) γ a d m M (t+1) := by
  rw [Nat.add_assoc]
  exact bound V hγ a d m M R (show z+j ≤ t+1 by omega)

theorem shifted_price {V C γ H : ℝ} (hV : 1 ≤ V) (hC : 1 ≤ C) (hγ : 0 < γ) (hH : 0 < H)
    (a d m M t : ℕ) :
    C*(1+(M:ℝ))^a * rate V γ a d m M (t+1) ^ a * H ≤
      C*factor V d m ^ a*exp γ*(1+(M:ℝ))^(a+d*a)*H*exp (γ*t) := by
  refine (price hV hC hγ hH a d m M (t+1)).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Time
end

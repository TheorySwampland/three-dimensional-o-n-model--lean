module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay the absolute errors for signed and real rows before beginning the finite telescoping expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

open Real (exp log)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {L j n k : ℕ} {M B H c A E K R σ : ℝ}


namespace Budget

variable (t : Budget u k L A σ) (r : ℝ)

theorem reserve (hj : 1 ≤ j) :
    exp (A*j) * (exp (-t.M*j)*(2 + (↑(L*j):ℝ)*(1+u.L))) ≤
      exp (-σ*j) * a.r^(L*j) := by
  have hf := flat (le_refl (1:ℝ)) (le_refl (L*j)) hj t.price
  rw [one_pow,mul_one] at hf
  refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq ?_
  have hr : exp ((↑(L*j):ℝ)*log a.r) = a.r^(L*j) := by
    rw [Real.exp_natCast_mul,Real.exp_log a.pos]
  rw [← hr,← Real.exp_add,← Real.exp_add,Nat.cast_mul]
  congr 1
  ring

theorem paid (hj : 1 ≤ j) (hK : K ≤ exp (A*j)) (hH : H ≤ exp (A*j)) :
    (t.fee r j hj).Paid K H (exp (-σ*j)) := by
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hL := u.reserve.rate.scale
  change K*((↑(L*j):ℝ)*((1+u.L)*exp (-t.M*j))) + 2*H*exp (-t.M*j) ≤
    exp (-σ*j) * a.r^(L*j)
  refine le_trans ?_ (t.reserve hj)
  have hk := mul_le_mul_of_nonneg_right hK
    (by positivity : 0 ≤ (↑(L*j):ℝ)*((1+u.L)*exp (-t.M*j)))
  have hh := mul_le_mul_of_nonneg_right hH (Real.exp_pos (-t.M*j)).le
  linarith only [hk,hh]

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end

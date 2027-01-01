module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay the first report by its absolute mass and each later report by its two prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

namespace Fee

variable (d : Fee κ)

def total (z : ℝ) (t : ℕ) := d.a.r^t * (d.a.T*z) + t*((1+d.u.L)*d.ξ)

theorem initial (hz : 0 ≤ z) : z ≤ d.total z 0 := by
  simpa only [total,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using
    (le_mul_of_one_le_left hz d.a.merge)

theorem first (z : ℝ) :
    d.a.r*(d.a.T*z) + (1+d.u.L)*d.ξ = d.total z 1 := by
  rw [total,pow_one,Nat.cast_one,one_mul]

theorem step (z : ℝ) (t : ℕ) :
    d.a.r * d.total z t + (1+d.u.L)*d.ξ ≤ d.total z (t+1) := by
  have he := mul_nonneg (zero_le_one.trans d.u.reserve.rate.scale) d.positive
  have h := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) he) d.a.small
  rw [total,total,pow_succ',Nat.cast_succ]
  linarith only [h]

theorem amplify {w p : ℝ} (h : w ≤ p) : d.a.r*w ≤ d.a.r*p :=
  mul_le_mul_of_nonneg_left h (d.a.positive.trans d.a.gap).le

end Fee

structure Route (S : System (↥V → A) κ) (d : Fee κ) (n : ℕ) where
  panel : ℕ → Panel (↥V → A)
  stage : ∀ j, j < n → Pass S d j (panel j) (panel (j+1))
  valid : ∀ j (hj : j < n), 0 < j → (stage j hj).Contracts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end

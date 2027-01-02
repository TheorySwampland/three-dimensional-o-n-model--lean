module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count the cost of short prediction steps in the depth of the chosen domain, without replacing it by the higher thickness parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

def gross (j : ℕ) (K : ℝ) := (3:ℝ)^(2*j+1)*K

def price (w : Price ν m ε) (j : ℕ) (B : ℝ) :=
  exp (2*ε*(2*j+w.q:ℕ))*B

theorem gross_bound (w : Price ν m ε) (h : Placed m N j d p)
    (hn : w.step^n ≤ d) (hK : 0 ≤ K) :
    3^(n+1)*K ≤ gross j K := by
  have he := (count w h hn).2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.succ_le_succ he)) hK

theorem cost_bound (w : Price ν m ε) (h : Placed m N j d p)
    (hn : w.step^n ≤ d) (hB : 0 ≤ B) :
    exp (2*ε*w.q)^(n+1)*B ≤ price w j B := by
  have he := (count w h hn).1
  refine mul_le_mul_of_nonneg_right ?_ hB
  rw [← exp_natCast_mul,exp_le_exp,mul_comm (↑(n+1:ℕ):ℝ),mul_assoc (2*ε),← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (by rw [Nat.mul_succ]; exact Nat.add_le_add_right he _))
      (mul_nonneg zero_le_two w.positive.le)

theorem grow (w : Price ν m ε) (hB : 0 ≤ B) (n : ℕ) :
    B ≤ exp (2*ε*w.q)^n*B := by
  have he := w.positive
  exact le_mul_of_one_le_left hB (one_le_pow₀ (one_le_exp (by positivity)))

theorem lost (w : Price ν m ε) (h : Placed m N j d p)
    (hn : w.step^n ≤ d) (he : 0 ≤ η) (hK : 0 ≤ K) (ht : η*gross j K ≤ 1) :
    η*(3^(n+1)*K) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (gross_bound w h hn hK) he).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end

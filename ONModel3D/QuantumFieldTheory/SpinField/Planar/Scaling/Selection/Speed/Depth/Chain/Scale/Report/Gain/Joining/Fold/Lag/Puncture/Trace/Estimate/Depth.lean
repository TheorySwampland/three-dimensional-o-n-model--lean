module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The governing logarithm is the ratio between the terminal and initial annuli. It may be much shorter than the depth used for the physical table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate

open Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open Expense (Position)
open Wedge (unit)
open scoped Classical Topology

variable {ν : State} {L r d l j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ t : ℝ}

theorem depth (hb : 0 < b) (ht : 0 < θ) (hc : 4*θ ≤ b) :
    ∀ᶠ t : ℝ in atTop, ∀ l d : ℕ, 0 < l → exp (b*t)*l ≤ d →
      ∃ a : ℕ, 16*l ≤ a ∧ exp (b/2*t)*l ≤ a ∧ 16*a ≤ d ∧
        32*exp (θ*t)*a ≤ d ∧ (d:ℝ) ≤ exp (2*θ*t)*a := by
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ht)).eventually_ge_atTop 64,
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hb))).eventually_ge_atTop 16]
    with t ht₀ he hs l d hl hd
  change 64 ≤ exp (θ*t) at he
  change 16 ≤ exp (b/2*t) at hs
  let x := exp (-(2*θ)*t)*d
  let a : ℕ := ⌈x⌉₊
  have hl' : exp (b/2*t)*l ≤ x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hc ht₀])) (Nat.cast_nonneg _)
  have hx : 1 ≤ x :=
    (one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity : 0 ≤ b/2*t))
      (Nat.one_le_cast.mpr hl)).trans hl'
  have hr₀ : x ≤ a := Nat.le_ceil _
  have hr₁ : (a:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans
    (by linarith only [hx])
  have h₂ : (d:ℝ) = exp (2*θ*t)*x := by
    rw [show x = exp (-(2*θ)*t)*d from rfl,← mul_assoc,← exp_add,neg_mul,add_neg_cancel,
      exp_zero,one_mul]
  have h₃ : 32*exp (θ*t)*a ≤ d := by
    refine (mul_le_mul_of_nonneg_left hr₁ (by positivity : 0 ≤ 32*exp (θ*t))).trans ?_
    rw [← mul_assoc,h₂,show 2*θ*t = θ*t + θ*t by ring,exp_add]
    exact mul_le_mul_of_nonneg_right
      ((show 32*exp (θ*t)*2 = 64*exp (θ*t) by ring).le.trans
        (mul_le_mul_of_nonneg_right he (exp_pos _).le)) (zero_le_one.trans hx)
  refine ⟨a,?_,hl'.trans hr₀,?_,h₃,h₂.trans_le (mul_le_mul_of_nonneg_left hr₀ (exp_pos _).le)⟩
  · exact_mod_cast (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) l)).trans
      (hl'.trans hr₀)
  exact_mod_cast (mul_le_mul_of_nonneg_right
    (by linarith only [he] : 16 ≤ 32*exp (θ*t)) (Nat.cast_nonneg (α := ℝ) a)).trans h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate
end

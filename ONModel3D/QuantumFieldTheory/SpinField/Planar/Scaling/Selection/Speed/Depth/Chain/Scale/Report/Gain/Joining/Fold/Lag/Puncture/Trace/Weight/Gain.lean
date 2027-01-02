module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take the same spatial cut in the inserted and reference terms. The polynomial enlargement of the inner radius is absorbed after choosing the gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight

open Filter Real WordJet
open Expense (Price)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k c : ℕ} {α C ε M K B η μ G h : ℝ} {p : Site}
    {w : Price ν m ε}

theorem gain {S T E A δ : ℝ} (hE : 8*μ ≤ E) (hμ : 0 ≤ μ)
    (hB : 0 ≤ B) (hb : B ≤ exp (3*μ*j))
    (hS : 0 ≤ S) (hs : S ≤ exp (μ*j)*T) (hh : 1 ≤ h) (ha : A ≤ δ) (hd : 0 ≤ δ) :
    (h^3)⁻¹*(B^2*S+A) ≤ exp (E*j)*(h^3)⁻¹*T + δ := by
  have hu := one_le_pow₀ hh (n := 3)
  have ht := nonneg_of_mul_nonneg_right (hS.trans hs) (exp_pos _)
  have he : exp (3*μ*j)^2*exp (μ*j) ≤ exp (E*j) := by
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α := ℝ) j),
      mul_nonneg hμ (Nat.cast_nonneg (α := ℝ) j)]
  have h₁ := mul_le_mul (pow_le_pow_left₀ hB hb 2) hs hS (sq_nonneg _)
  rw [← mul_assoc] at h₁
  rw [mul_add,mul_comm (exp _),mul_assoc]
  have h' := zero_le_one.trans hu
  refine add_le_add (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_right he ht)) (inv_nonneg.mpr h')) ?_
  exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr h')).trans
    (mul_le_of_le_one_left hd (inv_le_one_of_one_le₀ hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interpolate the simultaneous annular estimate with the unit bound for a product of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory Real Reference
open Chain.Scale.Report.Gain.Joining
open Shield.Frontier (reading bounded_reading moment)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {t η ρ ρ₀ α : ℝ}

theorem Paid.dilute (h : Paid q t η ρ₀ 1) (hρ : 0 < ρ₀) (hα : 0 < α) (hα' : α ≤ 1)
    (hr : ρ₀^α ≤ ρ) : Paid q t η ρ α := by
  intro I _ p hp d
  refine (h p hp d).mono fun n hn T f ht hx he => ?_
  have hi := bounded_reading (I := univ) fun i _ => Shield.Raw.Gate.report (hx i)
  have hu : moment q.toMeasure f univ ≤ 1 := by
    unfold moment
    simpa using (integral_mono (hi.integrable q.toMeasure)
      (integrable_const (1:ℝ)) hi.upper)
  have hb := hn T f ht hx he
  rw [one_mul] at hb
  let k := ∑ i, d i
  let a := exp (bill p) * ρ₀^k
  have ha : 0 < a := mul_pos (exp_pos _) (pow_pos hρ _)
  have hv : moment q.toMeasure f univ ≤ a^α := by
    rcases le_total a 1 with hs|hs
    · refine hb.trans ?_
      exact (rpow_one a).symm.trans_le (rpow_le_rpow_of_exponent_ge ha hs hα')
    exact hu.trans (one_le_rpow hs hα.le)
  refine hv.trans ?_
  dsimp only [a]
  rw [mul_rpow (exp_pos _).le (pow_pos hρ _).le,← exp_mul,mul_comm (bill p),
    ← rpow_natCast_mul hρ.le,mul_comm (k:ℝ),rpow_mul_natCast hρ.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg hρ.le _) hr _) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end

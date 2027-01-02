module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on the sum of all successive projected changes.
Only the ratio of the starting mesh to the perimeter, and the
absolute logarithmic loss there, enter its prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series

open Real
open Cap.Pass (coefficient)
open Twist.Log (loss)
open Refined.Dyadic (step)

variable {a A b q l s t δ : ℝ} {m n : ℕ}

open Lever (factor rate)

def base (A δ b : ℝ) := Lever.factor δ b * (2 * price A * loss b 30)

theorem factor_nonneg (hδ : 0 ≤ δ) (hb : 0 < b) : 0 ≤ Lever.factor δ b :=
  div_nonneg (mul_nonneg hδ (Boundary.multiplier_pos 40 40).le) hb.le

theorem base_nonneg (ha : 0 ≤ A) (hδ : 0 ≤ δ) (hb : 0 < b) : 0 ≤ base A δ b :=
  mul_nonneg (factor_nonneg hδ hb) (mul_nonneg (mul_nonneg zero_le_two (positive ha))
    (by unfold loss; positivity))

theorem bound (hq : 1 < q) (hl : 0 < l) (ht : 0 < t) (hb : 100*step t m ≤ l)
    (ha : 0 ≤ A) (hδ : 0 ≤ δ) (n : ℕ) :
    Lever.factor δ (step t (m+n)) * Lever.rate A q l (step t (m+n)) ≤
      base A δ (step t m) * term q n := by
  have hp := positive ha
  have h₁ := (pay ha (step t (m+n))).trans (mul_le_mul_of_nonneg_left (shift ht m n) hp)
  have h₂ := decay hq hl ht hb n
  have h₃ := Pass.positive ha (step t (m+n))
  have hs := Dyadic.pos ht (m+n)
  have hc := Dyadic.pos ht m
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two) h₂
      (Real.rpow_nonneg (by positivity) _) (by unfold loss; positivity))
    (factor_nonneg hδ hs)).trans_eq ?_
  rw [dyadic t m n,base,term,ratio,div_pow,inv_pow]
  unfold Lever.factor
  field_simp

theorem sum (hq : 1 < q) (hl : 0 < l) (ht : 0 < t) (hb : 100*step t m ≤ l)
    (ha : 0 ≤ A) (hδ : 0 ≤ δ) :
    let f := fun n => Lever.factor δ (step t (m+(n+1))) * Lever.rate A q l (step t (m+(n+1)))
    Summable f ∧ ∑' n, f n ≤ base A δ (step t m) * total q := by
  intro f
  have ht' := ((summable_nat_add_iff 1).mpr (summable hq)).mul_left (base A δ (step t m))
  have hh (n : ℕ) := bound hq hl ht hb ha hδ (n+1)
  have hs : Summable f := ht'.of_nonneg_of_le
    (fun _ => mul_nonneg (factor_nonneg hδ (Dyadic.pos ht _))
      (Lever.nonneg ha hl (Dyadic.pos ht _) _)) hh
  refine ⟨hs,?_⟩
  rw [total,← tsum_mul_left]
  exact hs.tsum_le_tsum hh ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series
end

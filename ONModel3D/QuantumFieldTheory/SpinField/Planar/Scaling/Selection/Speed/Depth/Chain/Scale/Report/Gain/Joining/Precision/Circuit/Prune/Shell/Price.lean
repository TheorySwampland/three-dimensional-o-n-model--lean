module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The logarithmic charge of one visited shell covers the fixed cost of a nonempty test, independently of the volume coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Finset MeasureTheory Critical
open Depth.Radial.Magnetic.Word.Restore.Product
open Real (exp log)
open scoped Classical

variable {I Ω B : Type} [Fintype I] [MeasurableSpace Ω] {u : I → Spot} {d : I → ℕ}
    {n m : ℕ} {H t P₁ θ α C : ℝ} (c : Chart m n H t u d)
    {ν₀ : Measure Ω}

theorem charge_large (u : I → Spot) (ht : 100 ≤ t) (hα : 0 < α)
    {S : Finset (Position d)} (hS : S.Nonempty) : 1 ≤ charge u d t α := by
  have : Nonempty (Position d) := ⟨hS.choose⟩
  have h₁ : 1 ≤ (Fintype.card (Position d):ℝ) := by exact_mod_cast Fintype.card_pos
  have h₂ : 1 ≤ log t := (Real.le_log_iff_exp_le (by linarith only [ht])).mpr
    (Real.exp_one_lt_three.le.trans (by linarith only [ht]))
  unfold charge
  rw [← position_count]
  exact le_add_of_nonneg_of_le (mul_nonneg hα.le (expense_nonneg _ _))
    (one_le_mul_of_one_le_of_one_le h₂ h₁)

theorem charge_bound (u : I → Spot) (d : I → ℕ) (ht : 100 ≤ t) (hα : 0 < α)
    (hα' : α ≤ 1) (hC : 0 < C) : C * rate u d t ≤ C/α * charge u d t α := by
  have h : α * rate u d t ≤ charge u d t α := by
    rw [rate,charge,mul_add]
    exact add_le_add_right (mul_le_of_le_one_left
      (mul_nonneg (Real.log_nonneg (by linarith only [ht])) (Nat.cast_nonneg _)) hα') _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_pos hC hα).le)
  exact le_of_eq (by field_simp)

def BufferPriced (ν₀ : Measure Ω) (Y : ∀ i, Ω → ↥(shell (c.u i) (c.z i)) → B)
    (P₁ θ α : ℝ) :=
  ∀ S : Finset (Position d),
    ∀ f : ∀ i, (↥(shell (c.u i) (c.z i)) → B) → ℝ,
    (∀ i ∈ S, ∀ y, f i y ∈ Set.Icc (0:ℝ) 1) →
    (∀ i ∈ S, (∫ x, f i (Y i x) ∂ν₀) ≤ θ) →
      (∫ x, ∏ i ∈ S, f i (Y i x) ∂ν₀) ≤ exp (charge u d t α) * (t^(-P₁))^S.card

theorem empty_buffer [IsProbabilityMeasure ν₀] (ht : 100 ≤ t) (hα : 0 < α)
    (Y : ∀ i, Ω → ↥(shell (c.u i) (c.z i)) → B)
    (f : ∀ i, (↥(shell (c.u i) (c.z i)) → B) → ℝ) (P₁ : ℝ) :
    (∫ x, ∏ i ∈ (∅ : Finset (Position d)), f i (Y i x) ∂ν₀) ≤
      exp (charge u d t α) * (t^(-P₁))^((∅ : Finset (Position d)).card) := by
  simpa using Real.one_le_exp (charge_nonneg u d (by linarith only [ht] : 1 ≤ t) hα.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end

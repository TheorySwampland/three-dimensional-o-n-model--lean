module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Scale

/-! The full family pays for all named ancestors once, independently of the subset of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Finset MeasureTheory Critical
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Chart Wide bill)
open Depth.Radial.Magnetic.Word.Restore.Product.Chart (spacing sizeAt label)
open Real (exp log)
open scoped Classical

variable {I Ω B : Type} [Fintype I] [MeasurableSpace Ω] {u : I → Spot} {d : I → ℕ}
    {n m i₀ : ℕ} {H t P₁ θ : ℝ} (c : Chart m n H t u d)
    {ν₀ : Measure Ω} {Y : ∀ i, Ω → ↥(shell (c.u i) (c.z i)) → B}

def rate (u : I → Spot) (d : I → ℕ) (t : ℝ) := bill u + log t * (∑ i, d i : ℕ)

theorem rate_nonneg (u : I → Spot) (d : I → ℕ) (ht : 100 ≤ t) : 0 ≤ rate u d t :=
  add_nonneg (Depth.Radial.Magnetic.Word.Restore.Product.expense_nonneg _ _)
    (mul_nonneg (Real.log_nonneg (by linarith only [ht])) (Nat.cast_nonneg _))

theorem rate_large (u : I → Spot) (ht : 100 ≤ t)
    {S : Finset (Position d)} (hS : S.Nonempty) : 1 ≤ rate u d t := by
  obtain ⟨i,_⟩ := hS
  let _ : Nonempty I := ⟨i.1⟩
  have h : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  exact le_add_of_le_of_nonneg
    (h.trans (Depth.Radial.Magnetic.Word.Restore.Product.expense_large _ _))
    (mul_nonneg (Real.log_nonneg (by linarith only [ht])) (Nat.cast_nonneg _))

def Priced (ν₀ : Measure Ω) (Y : ∀ i, Ω → ↥(shell (c.u i) (c.z i)) → B)
    (P₁ θ : ℝ) :=
  ∀ S : Finset (Position d),
    ∀ f : ∀ i, (↥(shell (c.u i) (c.z i)) → B) → ℝ,
    (∀ i ∈ S, ∀ y, f i y ∈ Set.Icc (0:ℝ) 1) →
    (∀ i ∈ S, (∫ x, f i (Y i x) ∂ν₀) ≤ θ) →
      (∫ x, ∏ i ∈ S, f i (Y i x) ∂ν₀) ≤ exp (rate u d t) * (t^(-P₁))^S.card

theorem empty_product [IsProbabilityMeasure ν₀] (ht : 100 ≤ t)
    (Y : ∀ i, Ω → ↥(shell (c.u i) (c.z i)) → B)
    (f : ∀ i, (↥(shell (c.u i) (c.z i)) → B) → ℝ) (P₁ : ℝ) :
    (∫ x, ∏ i ∈ (∅ : Finset (Position d)), f i (Y i x) ∂ν₀) ≤
      exp (rate u d t) * (t^(-P₁))^((∅ : Finset (Position d)).card) := by
  simpa using Real.one_le_exp (rate_nonneg u d ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end

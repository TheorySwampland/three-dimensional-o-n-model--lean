module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Saving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Spend
import Mathlib.Tactic.Linarith

/-! One threshold pays both halves of the averaged one-step budget.
The geometric loss and prediction loss may use different constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Filter Scale
open Trial.Magnetic (Tag)
open scoped ENNReal

theorem eventually_payment {α : ℝ} (ha : 0 < α) (C K B D : ℝ) (J : ℕ) :
    ∀ᶠ N : ℝ in atTop, 343 ≤ N ∧ K ≤ N ∧
      4 * spendConstant C K B J ≤ N^(tolerance α/2) ∧
      4 * D * magneticConstant α C J ≤ N^(epsilon α/4) := by
  filter_upwards [eventually_ge_atTop 343,eventually_ge_atTop K,
    eventually_spend ha C K B J,eventually_magnetic ha C D J]
    with N hn hk hb hd
  exact ⟨hn,hk,hb,hd⟩

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A B J C κ : ℝ} {c : Site}

theorem magnetic_exponent {α κ : ℝ} (hκ : 4*κ ≤ tolerance α) : 8*κ ≤ epsilon α := by
  unfold tolerance separation margin at hκ
  unfold epsilon
  linarith only [hκ,sq_nonneg α]

theorem MagneticPrice.paid_height (p : t.MagneticPrice U V F E A)
    (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hF : F ∅ = 0) (hB : 0 ≤ B) (he : E ≤ B / N^4) (ha : A ≤ B * (1+J))
    (hc : 1 ≤ C) (hκ : 4*κ ≤ tolerance t.α)
    (hroom : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Tag → ℝ≥0∞) (hm : ∀ L, Inside V L → Measurable fun x => G x L)
    (hp : ∀ L, Inside V L → 0 ≤ F L)
    (hg : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal (C / (N^κ)^2 * (1+J) / 4) :=
  (p.completed_height hu hn μ G hm hp hg).trans (ENNReal.ofReal_le_ofReal
    (p.paid hu hn hF hB (le_add_of_nonneg_right hj) he ha hc (magnetic_exponent hκ) hroom))

/-- If the price on a prefix is the height integral itself, finiteness
and measurability suffice to pass back to the nonnegative integral. -/
theorem MagneticPrice.integrated {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G : X → Finset Tag → ℝ≥0∞}
    (p : t.MagneticPrice U V (fun L => (∫⁻ x, G x L ∂μ).toReal) E A)
    (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 0 ≤ J)
    (hF : (∫⁻ x, G x ∅ ∂μ) = 0) (hB : 0 ≤ B) (he : E ≤ B / N^4) (ha : A ≤ B * (1+J))
    (hc : 1 ≤ C) (hκ : 4*κ ≤ tolerance t.α)
    (hroom : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (hm : ∀ L, Inside V L → Measurable fun x => G x L)
    (hf : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≠ ∞) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal (C / (N^κ)^2 * (1+J) / 4) :=
  p.paid_height hu hn hj (by rw [hF,ENNReal.toReal_zero]) hB he ha hc hκ hroom μ G hm
    (fun _ _ => ENNReal.toReal_nonneg) (fun L hL => (ENNReal.ofReal_toReal (hf L hL)).symm.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

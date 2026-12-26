module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Budget
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-! Integrating the affine estimate for the change of variables. In
particular the price and the count of exceptional sites are paid for once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Tangent
open Coordinate (scale)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem pair_add {f g : X → ℝ} {a b : ℝ}
    (hf : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ a)
    (hg : Integrable g μ ∧ (∫ x, g x ∂μ) ≤ b) :
    Integrable (fun x => f x + g x) μ ∧ (∫ x, f x + g x ∂μ) ≤ a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1]; exact add_le_add hf.2 hg.2⟩

private theorem pair_mul {f : X → ℝ} {a c : ℝ} (hc : 0 ≤ c)
    (hf : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ a) :
    Integrable (fun x => c * f x) μ ∧ (∫ x, c * f x ∂μ) ≤ c * a :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.2 hc⟩

variable [IsProbabilityMeasure μ]

private theorem pair_const (μ : Measure X) [IsProbabilityMeasure μ] (a : ℝ) :
    Integrable (fun _ => a) μ ∧ (∫ _ : X, a ∂μ) ≤ a :=
  ⟨integrable_const a, by simp⟩

theorem average_estimate (D b τ : ℝ) (n : ℕ) {K P L : ℝ}
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hL : 0 ≤ L)
    {k w m j r : X → ℝ} {B W M J R : ℝ}
    (hk : Integrable k μ ∧ (∫ x, k x ∂μ) ≤ B)
    (hw : Integrable w μ ∧ (∫ x, w x ∂μ) ≤ W)
    (hm : Integrable m μ ∧ (∫ x, m x ∂μ) ≤ M)
    (hj : Integrable j μ ∧ (∫ x, j x ∂μ) ≤ J)
    (hr : Integrable r μ ∧ (∫ x, r x ∂μ) ≤ R) :
    let cost := fun x => estimate D b K τ P L n (k x) (w x) (m x) (j x) (r x)
    Integrable cost μ ∧ (∫ x, cost x ∂μ) ≤ estimate D b K τ P L n B W M J R := by
  have h1 := pair_mul (show 0 ≤ (4 * D ^ 2 + 4 + 4 * K ^ 2 + 2 * K) * scale b ^ 2 +
    2 / τ ^ 2 by positivity) hm
  have h2 := pair_mul (show 0 ≤ 8 * scale b ^ 2 * P ^ 2 * Real.exp (-K) by positivity) hr
  have h3 := pair_mul (show 0 ≤ (2 : ℝ) by positivity) hj
  have h4 := pair_mul (show 0 ≤ 2 * scale b ^ 2 * P ^ 2 by positivity)
    (pair_add (pair_add hw (pair_mul hL hk))
      (pair_const μ (Real.exp (Angular.price D 3) * n * Real.exp (-K))))
  have h5 := pair_mul (show 0 ≤ L + D ^ 2 / 2 * P by positivity) hk
  exact pair_add (pair_add (pair_add (pair_add h1 h2) h3) h4) h5

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end

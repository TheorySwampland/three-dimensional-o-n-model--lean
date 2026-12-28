module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Partition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Integrating an absolute value can be approximated from below
by adding the absolute integrals of finitely many continuous bins.
The loss depends on the oscillation inside each bin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open MeasureTheory

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ε : ℝ}

private def orientation (a : ℝ) := if 0 ≤ a then (1 : ℝ) else -1

private theorem sign_le (a b : ℝ) : orientation a * b ≤ |b| := by
  unfold orientation
  split
  · rw [one_mul]
    exact le_abs_self _
  rw [neg_one_mul]
  exact neg_le_abs _

private theorem oscillation {x a : ℝ} (h : |x - a| ≤ ε) :
    |x| ≤ orientation a * x + 2 * ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold orientation
  split <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem one_bin (ρ : Measure Y) [IsFiniteMeasure ρ] {f : Y → ℝ}
    (hf : Continuous f) (φ : C(Y,ℝ)) (hφ : ∀ y, 0 ≤ φ y) (a : ℝ)
    (ha : ∀ y, φ y ≠ 0 → |f y - a| ≤ ε) :
    (∫ y, φ y * |f y| ∂ρ) ≤ |∫ y, φ y * f y ∂ρ| + 2 * ε * ∫ y, φ y ∂ρ := by
  have hi : Integrable (fun y => φ y * f y) ρ :=
    (φ.continuous.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj := φ.continuous.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  refine le_trans ?_ (add_le_add (sign_le a _) le_rfl)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono ((φ.continuous.mul hf.abs).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hi.const_mul _).add (hj.const_mul _)) (fun y => ?_)
  change φ y * |f y| ≤ orientation a * (φ y * f y) + 2 * ε * φ y
  by_cases h : φ y = 0
  · simp [h]
  linarith only [mul_le_mul_of_nonneg_left (oscillation (ha y h)) (hφ y)]

theorem Bins.approximate {ι : Type} [Fintype ι] {φ : ι → C(Y,ℝ)}
    (h : Bins φ) (ρ : Measure Y) [IsProbabilityMeasure ρ] {f : Y → ℝ}
    (hf : Continuous f) (a : ι → ℝ)
    (ha : ∀ i y, φ i y ≠ 0 → |f y - a i| ≤ ε) :
    (∫ y, |f y| ∂ρ) ≤ (∑ i, |∫ y, φ i y * f y ∂ρ|) + 2 * ε := by
  have hi (j) : Integrable (fun y => φ j y * |f y|) ρ :=
    ((φ j).continuous.mul hf.abs).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (j) : Integrable (φ j) ρ :=
    (φ j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => one_bin ρ hf (φ i) (h.pos i) (a i) (ha i))
  rw [← integral_finsetSum _ (fun i _ => hi i), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => hj i)] at he
  simpa only [← Finset.sum_mul, h.sum, one_mul, integral_const, probReal_univ, one_smul,
    mul_one] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end

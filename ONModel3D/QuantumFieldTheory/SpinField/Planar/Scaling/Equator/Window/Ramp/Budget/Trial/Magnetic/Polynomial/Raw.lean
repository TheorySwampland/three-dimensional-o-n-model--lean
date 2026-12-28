module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Marked
import Mathlib.Tactic.Positivity

/-! # Unclipped likelihood and trial numerator under the labeled word bound -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

open FixedCenter.Large.Wick (matching matching_insert)

variable {μ : Channel.State} {A : Finset Tag} {j : Tag} {m : Tag → ℝ} {B : Tag → Tag → ℝ}

theorem WordBound.old (h : WordBound μ A m B) :
    Dominates μ A (fun _ => 1) 1 (centered (matching m B)) := by
  intro S hS k
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [centered]
  have hb : |∫ σ, ∏ x ∈ S, leg x (k x) σ ∂μ.toMeasure| ≤ matching m B S :=
    h S id k (fun _ hx => hS hx)
  simpa only [one_mul,centered,ite_eq_right hs.ne_empty,sub_zero] using hb

theorem WordBound.trial (h : WordBound μ (insert j A) m B)
    (hB : ∀ i j, B i j = B j i) (hj : j ∉ A) (i : Fin 2) :
    Dominates μ A (leg j i) (∫ σ, leg j i σ ∂μ.toMeasure)
      (centered (marked (m j) (B j) (matching m B))) := by
  intro S hS k
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [centered]
  have hj' : j ∉ S := fun ht => hj (hS ht)
  have hb : |∫ σ, ∏ x ∈ insert j S, leg x (Function.update k j i x) σ ∂μ.toMeasure| ≤
      matching m B (insert j S) :=
    h (insert j S) id (Function.update k j i) (fun _ hx => insert_subset_insert j hS hx)
  have he (σ : Channel.Field) :
      (∏ x ∈ insert j S, leg x (Function.update k j i x) σ) =
        leg j i σ * ∏ x ∈ S, leg x (k x) σ := by
    rw [prod_insert hj',Function.update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (show x ≠ j from fun e => hj' (e ▸ hx))])
  simp only [he,matching_insert hB hj'] at hb
  simp only [centered,ite_eq_right hs.ne_empty,sub_zero,marked]
  exact hb

theorem WordBound.power_old (h : WordBound μ A m B) (hB : ∀ i j, B i j = B j i)
    (r : ℕ) (ht : interaction A (2 * price r) m B ≤ 1 / 2) :
    Power r (fun y => polynomial μ A (fun _ => 1) 1 y ^ 2)
      (2 * interaction A (2 * price r) m B) :=
  (polynomial_power continuous_const h.old r).mono
    (centered_le A (mul_nonneg (by norm_num) (price_pos r).le) m hB ht)

theorem WordBound.power_trial (h : WordBound μ (insert j A) m B)
    (hB : ∀ i j, B i j = B j i) (hj : j ∉ A) (i : Fin 2)
    (r : ℕ) (ht : interaction A (2 * price r) m B ≤ 1 / 2)
    (ht' : interaction A (2 * (2 * price r)) m B ≤ 1 / 2) :
    Power r (fun y => polynomial μ A (leg j i) (∫ σ, leg j i σ ∂μ.toMeasure) y ^ 2)
      (4 * m j ^ 2 * interaction A (2 * price r) m B +
        8 * (2 * price r) * (∑ x ∈ A, B j x ^ 2)) :=
  (polynomial_power (continuous_leg j i) (h.trial hB hj i) r).mono
    (marked_le A (mul_nonneg (by norm_num) (price_pos r).le) m hB ht ht' _ _)

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A telescoping estimate on the unit interval converts separate
absolute moment errors into one quadratic product error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Filter Reference Stress Meet.Reading
open Recovery.Letter
open Equator.Rigid (normalizedLaw)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

open Finset

private theorem prod_unit (f : Fin n → ℝ) (hf : ∀ k, |f k| ≤ 1) (s : Finset (Fin n)) :
    |∏ k ∈ s, f k| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => hf k)

private theorem telescoping (f g : Fin n → ℝ)
    (hf : ∀ k, |f k| ≤ 1) (hg : ∀ k, |g k| ≤ 1) (s : Finset (Fin n)) :
    |(∏ k ∈ s, f k) - ∏ k ∈ s, g k| ≤ ∑ k ∈ s, |f k - g k| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let a := ∏ k ∈ s, f k
    let b := ∏ k ∈ s, g k
    rw [show f i*a - g i*b = (f i - g i)*b + f i*(a-b) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (prod_unit g hg s)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans ih

theorem square_error {μ : Measure (Field 2)} [IsProbabilityMeasure μ]
    (f g : Fin n → Field 2 → ℝ) (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (h₁ : ∀ k ω, |f k ω| ≤ 1) (h₂ : ∀ k ω, |g k ω| ≤ 1)
    {τ : ℝ} (hτ : ∀ k, (∫ ω, |f k ω - g k ω| ∂μ) ≤ τ) :
    lpNorm ((fun ω => ∏ k, f k ω) - (fun ω => ∏ k, g k ω)) 2 μ ≤ Real.sqrt (2 * (n:ℝ) * τ) := by
  have hb (k : Fin n) (ω : Field 2) : |f k ω - g k ω| ≤ 2 := by
    exact (abs_sub _ _).trans ((add_le_add (h₁ k ω) (h₂ k ω)).trans_eq (one_add_one_eq_two))
  have hi (k : Fin n) : Integrable (fun ω => |f k ω - g k ω|) μ :=
    (integrable_const (2:ℝ)).mono' ((hf k).sub (hg k)).abs.aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hb k ω)
  rw [norm_square (μ := μ) (((Finset.measurable_prod univ fun k _ => hf k).sub
    (Finset.measurable_prod univ fun k _ => hg k))).aestronglyMeasurable]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum univ (fun k _ => hi k)).const_mul 2)
    (.of_forall fun ω => ?_)).trans ?_)
  · simp only [Pi.sub_apply]
    have hm k := h₁ k ω
    have hn k := h₂ k ω
    rw [← sq_abs, sq]
    exact mul_le_mul ((abs_sub _ _).trans
      ((add_le_add (prod_unit _ hm univ) (prod_unit _ hn univ)).trans_eq one_add_one_eq_two))
        (telescoping _ _ hm hn univ) (abs_nonneg _) zero_le_two
  · rw [integral_const_mul, integral_finsetSum _ (fun k _ => hi k),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun k _ => hτ k).trans_eq
      (by simp)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end

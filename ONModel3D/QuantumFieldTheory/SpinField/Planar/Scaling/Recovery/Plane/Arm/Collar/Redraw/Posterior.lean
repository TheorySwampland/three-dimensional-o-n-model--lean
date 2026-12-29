module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Redraw.Definition

/-! Bounds and the weighted test identity for a finite record posterior. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Hole
open Hole.Assembly (divide divide_rest)

local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "weight" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {D A : Finset α}
  {I : Type} [DecidableEq I]

theorem posterior_nonneg (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D)
    (f : Pat D → I) (i : I) (w : Pat D) : 0 ≤ posterior μ hA f i w := by
  unfold posterior Forecast.forecast Variance.mean
  apply div_nonneg (sum_nonneg fun y _ => ?_)
    (Variance.mass_nonneg (fun _ _ => UniqueCFT.Entropy.weight_nonneg μ _) _)
  apply mul_nonneg (UniqueCFT.Entropy.weight_nonneg μ _)
  simp only [Forecast.table]
  split_ifs <;> norm_num

theorem posterior_le_one (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D)
    (f : Pat D → I) (i : I) (w : Pat D) : posterior μ hA f i w ≤ 1 := by
  rw [← abs_of_nonneg (posterior_nonneg μ hA f i w)]
  apply Forecast.forecast_le
  intro v
  split_ifs <;> norm_num

theorem posterior_rest (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D)
    (f : Pat D → I) (i : I) {w v : Pat D} (h : rest A w = rest A v) :
    posterior μ hA f i w = posterior μ hA f i v := by
  simp only [posterior, h]

/-- Testing the posterior against a function of the retained digits gives the
same weighted sum as testing the label indicator itself. -/
theorem posterior_test (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D)
    (f : Pat D → I) (i : I) (k : Pat (D \ A) → ℝ) :
    ∑ w : Pat D, weight μ w * (posterior μ hA f i w * k (rest A w)) =
      ∑ w : Pat D, weight μ w * ((if f w = i then (1 : ℝ) else 0) * k (rest A w)) := by
  let P := Forecast.joint μ hA
  let G := Forecast.table hA (fun w => if f w = i then (1 : ℝ) else 0)
  let g (w : Pat D) : ℝ := if f w = i then 1 else 0
  change ∑ w, weight μ w * (posterior μ hA f i w * k (rest A w)) =
    ∑ w, weight μ w * (g w * k (rest A w))
  rw [← (divide hA).symm.sum_comp (fun w => weight μ w * (posterior μ hA f i w * k (rest A w))),
    ← (divide hA).symm.sum_comp (fun w => weight μ w * (g w * k (rest A w)))]
  simp only [Fintype.sum_prod_type, posterior, divide_rest]
  apply sum_congr rfl
  intro u _
  change (∑ v, P u v * (Variance.mean P G u * k u)) = ∑ v, P u v * (G u v * k u)
  have hP (u v) : 0 ≤ P u v := UniqueCFT.Entropy.weight_nonneg μ _
  have hm : Variance.mass P u * Variance.mean P G u = ∑ v, P u v * G u v := by
    by_cases hz : Variance.mass P u = 0
    · have hp (v) : P u v = 0 :=
        le_antisymm ((Variance.le_mass hP u v).trans_eq hz) (hP u v)
      simp only [hz, hp, zero_mul, sum_const_zero]
    · rw [Variance.mean, ← mul_div_assoc, mul_div_cancel_left₀ _ hz]
  calc
    _ = (Variance.mass P u * Variance.mean P G u) * k u := by
      rw [mul_assoc, Variance.mass, sum_mul]
    _ = _ := by rw [hm, sum_mul]; simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

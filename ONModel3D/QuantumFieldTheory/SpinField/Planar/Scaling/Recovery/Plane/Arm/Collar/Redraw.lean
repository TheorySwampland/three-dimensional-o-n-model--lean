module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Redraw.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A bounded finite product approximation of the conditional square-root density. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Hole

local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "weight" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {D X Y : Finset α}
  {I : Type} [DecidableEq I]

private theorem loss_le {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    d * (d * |d⁻¹ - (d + r)⁻¹|) ≤ r := by
  by_cases hz : d = 0
  · simpa only [hz, zero_mul] using hr.le
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
  have hden : 0 < d + r := add_pos hp hr
  rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hp (le_add_of_nonneg_right hr.le))),
    mul_sub, mul_inv_cancel₀ hz]
  calc
    _ = r * (d / (d + r)) := by field_simp; ring
    _ ≤ r := mul_le_of_le_one_right hr.le
      ((div_le_one hden).mpr (le_add_of_nonneg_right hr.le))

private theorem label_loss (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D)
    (hY : Y ⊆ D) (hd : Disjoint X Y) (f : Pat D → I)
    (hf : ∀ w v, rest Y w = rest Y v → f w = f v) {r : ℝ} (hr : 0 < r) (i : I) :
    ∑ w : Pat D, Law.splitWeight μ X Y w * ((if f w = i then (1 : ℝ) else 0) *
      |posterior μ hX f i w / posterior μ (union_subset hX hY) f i w -
        posterior μ hX f i w / (posterior μ (union_subset hX hY) f i w + r)|) ≤ r := by
  let hXY := union_subset hX hY
  let b := Forecast.forecast μ hX (fun v => if f v = i then (1 : ℝ) else 0)
  let d := Forecast.forecast μ hXY (fun v => if f v = i then (1 : ℝ) else 0)
  let z : Pat (D \ X) → Pat (D \ (X ∪ Y)) :=
    restrictBits (sdiff_subset_sdiff_right D subset_union_left)
  let K (u : Pat (D \ X)) := |b u / d (z u) - b u / (d (z u) + r)|
  let loss (t : ℝ) := t * |t⁻¹ - (t + r)⁻¹|
  have hb (w : Pat D) : 0 ≤ b (rest X w) := posterior_nonneg μ hX f i w
  have ht (w : Pat D) : 0 ≤ d (rest (X ∪ Y) w) := posterior_nonneg μ hXY f i w
  change ∑ w : Pat D, Law.splitWeight μ X Y w *
    ((if f w = i then (1 : ℝ) else 0) * K (rest X w)) ≤ r
  calc
    _ = ∑ w : Pat D, Law.splitWeight μ X Y w *
        (d (rest (X ∪ Y) w) * K (rest X w)) := split_posterior_test μ hX hY hd f hf i K
    _ = ∑ w : Pat D, weight μ w * (d (rest (X ∪ Y) w) * K (rest X w)) :=
      Law.marginal μ hX hY hd (fun u => d (z u) * K u)
    _ = ∑ w : Pat D, weight μ w * (b (rest X w) * loss (d (rest (X ∪ Y) w))) := by
      refine sum_congr rfl fun w _ => congrArg (weight μ w * ·) ?_
      change d (rest (X ∪ Y) w) *
        |b (rest X w) / d (rest (X ∪ Y) w) - b (rest X w) / (d (rest (X ∪ Y) w) + r)| = _
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_nonneg (hb w)]
      exact mul_left_comm _ _ _
    _ = ∑ w : Pat D, weight μ w * ((if f w = i then (1 : ℝ) else 0) *
        loss (d (rest (X ∪ Y) w))) := posterior_test μ hX f i (fun u => loss (d (z u)))
    _ = ∑ w : Pat D, weight μ w * (d (rest (X ∪ Y) w) * loss (d (rest (X ∪ Y) w))) :=
      (posterior_test μ hXY f i (loss ∘ d)).symm
    _ ≤ ∑ w : Pat D, weight μ w * r := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (loss_le hr (ht w)) (UniqueCFT.Entropy.weight_nonneg μ _)
    _ = r := by rw [← sum_mul, UniqueCFT.Entropy.sum_weight, one_mul]

/-- Regularizing the finite posterior mixture costs at most one copy of the
regularization parameter per label in squared amplitude error. -/
theorem regularized [Fintype I] (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D) (hY : Y ⊆ D)
    (hd : Disjoint X Y) (f : Pat D → I) (hf : ∀ w v, rest Y w = rest Y v → f w = f v)
    {r : ℝ} (hr : 0 < r) :
    ∑ w : Pat D, (Real.sqrt (weight μ w) -
      (∑ i, (if f w = i then (1 : ℝ) else 0) *
        Real.sqrt (posterior μ hX f i w / (posterior μ (union_subset hX hY) f i w + r))) *
          Real.sqrt (Law.splitWeight μ X Y w))^2 ≤ defect μ hX hY f + r * Fintype.card I := by
  let hXY := union_subset hX hY
  let q := Law.splitWeight μ X Y (D := D)
  let R₀ (w : Pat D) (i : I) := posterior μ hX f i w / posterior μ hXY f i w
  let R₁ (w : Pat D) (i : I) := posterior μ hX f i w / (posterior μ hXY f i w + r)
  have hq (w : Pat D) : 0 ≤ q w := Law.splitWeight_nonneg μ X Y w
  have hR (w : Pat D) : 0 ≤ R₁ w (f w) :=
    div_nonneg (posterior_nonneg μ hX f _ w)
      (add_nonneg (posterior_nonneg μ hXY f _ w) hr.le)
  have hs (w : Pat D) : (∑ i, (if f w = i then (1 : ℝ) else 0) * Real.sqrt (R₁ w i)) =
      Real.sqrt (R₁ w (f w)) := by
    rw [sum_eq_single_of_mem (f w) (mem_univ _)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  have hdif (w : Pat D) : |q w * R₀ w (f w) - q w * R₁ w (f w)| =
      ∑ i, q w * ((if f w = i then (1 : ℝ) else 0) * |R₀ w i - R₁ w i|) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hq w), sum_eq_single_of_mem (f w) (mem_univ _)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  change ∑ w : Pat D, (Real.sqrt (weight μ w) -
    (∑ i, (if f w = i then (1 : ℝ) else 0) * Real.sqrt (R₁ w i)) * Real.sqrt (q w))^2 ≤ _
  calc
    _ ≤ ∑ w : Pat D, |weight μ w - q w * R₁ w (f w)| := by
      refine sum_le_sum fun w _ => ?_
      rw [hs, ← Real.sqrt_mul (hR w), mul_comm (R₁ w (f w))]
      exact Scaling.Equator.Contact.Outer.Channel.sqrt_sub_sq
        (UniqueCFT.Entropy.weight_nonneg μ _) (mul_nonneg (hq w) (hR w))
    _ ≤ ∑ w : Pat D, (|weight μ w - q w * R₀ w (f w)| +
        |q w * R₀ w (f w) - q w * R₁ w (f w)|) :=
      sum_le_sum fun _ _ => abs_sub_le _ _ _
    _ = defect μ hX hY f + ∑ i, ∑ w : Pat D,
        q w * ((if f w = i then (1 : ℝ) else 0) * |R₀ w i - R₁ w i|) := by
      simp only [sum_add_distrib, hdif]
      rw [sum_comm]
      rfl
    _ ≤ defect μ hX hY f + ∑ _i : I, r := add_le_add (le_refl _)
      (sum_le_sum fun i _ => label_loss μ hX hY hd f hf hr i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card I : ℝ) r]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

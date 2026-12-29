module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Square error and conditional products on finite pattern tables. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict

open MeasureTheory Finset UniqueCFT.Entropy
open Recovery.Plane.Hole.Assembly Recovery.Plane.Hole.Forecast
open Scaling.Equator.Loop.Time.Light.Wave (rest rest_iff restrictBits)

local notation "Pattern" => UniqueCFT.Entropy.Pattern
local notation "weight" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {D A X Y : Finset α}
    (μ : ProbabilityMeasure (α → Bool))

private theorem centered (ha : A ⊆ D) (f : Pattern D → ℝ) (x : Pattern (D \ A)) :
    (∑ y, joint μ ha x y * (table ha f x y - forecast μ ha f x)) = 0 := by
  rw [forecast, Hole.Variance.mean]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  change _ - Hole.Variance.mass (joint μ ha) x * (_ / Hole.Variance.mass (joint μ ha) x) = 0
  by_cases hx : Hole.Variance.mass (joint μ ha) x = 0
  · have hz (y : Pattern A) : joint μ ha x y = 0 := by
      refine le_antisymm ?_ (weight_nonneg μ _)
      exact (Hole.Variance.le_mass (p := joint μ ha) (fun a b => weight_nonneg μ _) x y).trans_eq hx
    simp [hx, hz]
  · field_simp [hx]
    ring

theorem variance (ha : A ⊆ D) (f : Pattern D → ℝ) (g : Pattern (D \ A) → ℝ) :
    (∑ w, weight μ w * (f w - g (rest A w)) ^ 2) =
      (∑ w, weight μ w * (f w - forecast μ ha f (rest A w)) ^ 2) +
      (∑ w : Pattern D, weight μ w * (forecast μ ha f (rest A w) - g (rest A w)) ^ 2) := by
  rw [← sum_table ha (fun w => weight μ w * (f w - g (rest A w)) ^ 2),
    ← sum_table ha (fun w => weight μ w * (f w - forecast μ ha f (rest A w)) ^ 2),
    ← sum_table ha (fun w => weight μ w * (forecast μ ha f (rest A w) - g (rest A w)) ^ 2),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [table, divide_rest]
  change (∑ y, joint μ ha x y * (table ha f x y - g x) ^ 2) = _
  calc
    _ = (∑ y, (joint μ ha x y * (table ha f x y - forecast μ ha f x)^2 +
          joint μ ha x y * (forecast μ ha f x - g x)^2)) +
        (∑ y, (joint μ ha x y * (table ha f x y - forecast μ ha f x)) *
          (2 * (forecast μ ha f x - g x))) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [← sum_mul, centered μ ha f x, zero_mul, add_zero, sum_add_distrib]
      rfl

private theorem sum_completion {B : Finset α} (hB : B ⊆ D) (z : Pattern (D \ B))
    (p : Pattern B → Pattern D) (hr : ∀ v, rest B (p v) = z)
    (hb : ∀ v, restrictBits hB (p v) = v) :
    (∑ v, weight μ (p v)) = weight μ z := by
  have he (v : Pattern B) : p v = (divide hB).symm (z,v) := by
    apply (divide hB).injective
    rw [Equiv.apply_symm_apply, divide_apply, hr, hb]
  simp_rw [he]
  exact joint_mass μ hB z

/-- The two records, made independent conditionally on their common part,
multiply through the two conditional forecasts of the original law. -/
theorem resample (hXY : X ∪ Y ⊆ D) (hd : Disjoint X Y)
    (f : Pattern (D \ Y) → ℝ) (h : Pattern (D \ X) → ℝ) :
    (∑ w, Law.splitWeight μ X Y w * (f (rest Y w) * h (rest X w))) =
      ∑ w, weight μ w *
        (forecast μ hXY (f ∘ rest Y) (rest (X ∪ Y) w) *
          forecast μ hXY (h ∘ rest X) (rest (X ∪ Y) w)) := by
  let Z := D \ (X ∪ Y)
  let e : Pattern (X ∪ Y) ≃ Pattern X × Pattern Y := split hd rfl
  let p (z : Pattern Z) (x : Pattern X) (y : Pattern Y) :=
    (divide hXY).symm (z,e.symm (x,y))
  have hX : X ⊆ D := subset_union_left.trans hXY
  have hY : Y ⊆ D := subset_union_right.trans hXY
  have hpZ (z x y) : rest (X ∪ Y) (p z x y) = z := divide_rest hXY _ _
  have hpX (z x y) : restrictBits hX (p z x y) = x := by
    have he := congrArg (fun v => (e v).1) (divide_hole hXY z (e.symm (x,y)))
    rw [e.apply_symm_apply] at he
    exact he
  have hpY (z x y) : restrictBits hY (p z x y) = y := by
    have he := congrArg (fun v => (e v).2) (divide_hole hXY z (e.symm (x,y)))
    rw [e.apply_symm_apply] at he
    exact he
  let a (z : Pattern Z) (x : Pattern X) := rest Y (p z x (fun _ => false))
  let b (z : Pattern Z) (y : Pattern Y) := rest X (p z (fun _ => false) y)
  have ha (z x y) : rest Y (p z x y) = a z x :=
    (rest_iff hd.symm hX (union_comm Y X) _ _).mpr
      ⟨(hpX ..).trans (hpX ..).symm, (hpZ ..).trans (hpZ ..).symm⟩
  have hb (z x y) : rest X (p z x y) = b z y :=
    (rest_iff hd hY rfl _ _).mpr
      ⟨(hpY ..).trans (hpY ..).symm, (hpZ ..).trans (hpZ ..).symm⟩
  let F (z : Pattern Z) (x : Pattern X) := weight μ (a z x) * f (a z x)
  let H (z : Pattern Z) (y : Pattern Y) := weight μ (b z y) * h (b z y)
  have sum_row (g : Pattern (X ∪ Y) → ℝ) :
      (∑ u, g u) = ∑ x, ∑ y, g (e.symm (x,y)) := by
    rw [← e.symm.sum_comp g, Fintype.sum_prod_type]
  have hF (z : Pattern Z) :
      forecast μ hXY (f ∘ rest Y) z = (∑ x, F z x) / weight μ z := by
    rw [forecast, Hole.Variance.mean, joint_mass, sum_row]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    change (∑ y, weight μ (p z x y) * f (rest Y (p z x y))) = _
    simp_rw [ha]
    rw [← sum_mul, sum_completion μ hY (a z x) (p z x) (ha z x) (hpY z x)]
  have hH (z : Pattern Z) :
      forecast μ hXY (h ∘ rest X) z = (∑ y, H z y) / weight μ z := by
    rw [forecast, Hole.Variance.mean, joint_mass, sum_row, sum_comm]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    change (∑ x, weight μ (p z x y) * h (rest X (p z x y))) = _
    simp_rw [hb]
    rw [← sum_mul, sum_completion μ hX (b z y) (fun x => p z x y)
      (fun x => hb z x y) (fun x => hpX z x y)]
  let test (z : Pattern Z) :=
    forecast μ hXY (f ∘ rest Y) z * forecast μ hXY (h ∘ rest X) z
  change _ = ∑ w : Pattern D, weight μ w * test (restrictBits (sdiff_subset : Z ⊆ D) w)
  rw [Hole.Entropy.sum_weight_mul_restrict μ sdiff_subset test,
    ← sum_table hXY (fun w => Law.splitWeight μ X Y w * (f (rest Y w) * h (rest X w)))]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [test]
  rw [sum_row, hF, hH]
  change (∑ x, ∑ y, Law.splitWeight μ X Y (p z x y) *
    (f (rest Y (p z x y)) * h (rest X (p z x y)))) = _
  calc
    _ = ∑ x, ∑ y, (F z x * H z y) / weight μ z := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [Law.splitWeight, ha, hb, hpZ]
      unfold F H
      ring
    _ = ((∑ x, F z x) * (∑ y, H z y)) / weight μ z := by
      simp_rw [← sum_div, ← mul_sum, ← sum_mul]
    _ = _ := by
      by_cases hz : weight μ z = 0
      · simp [hz]
      · field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict

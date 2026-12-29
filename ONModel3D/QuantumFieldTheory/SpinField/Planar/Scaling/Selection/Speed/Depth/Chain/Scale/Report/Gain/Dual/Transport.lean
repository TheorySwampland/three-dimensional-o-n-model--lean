module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
import Mathlib.Tactic.Positivity

/-! Transport finite tests into a common fine window and then through the actual channel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Clipping (direct)
open Meet.Reading (record project fiber signed_fiber)
open Meet.Taylor (table kernel)
open scoped Classical

variable {A : Type} [Fintype A] {S V T : Finset Site}

private theorem sum_lift (h : S ⊆ V) (u : (↥V → A) → ℝ) (f : (↥S → A) → ℝ) :
    (∑ x, u x * f (project h x)) = ∑ y, (∑ x with project h x = y, u x) * f y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) h)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {b : ℕ} {K : Channel b A}

theorem direct_lift (p q : Letters A) (h : S ⊆ V) (f : (↥S → A) → ℝ) :
    direct (record p q V) (fun x => f (project h x)) = direct (record p q S) f := by
  change (∑ x, (entries p V x - entries q V x) * f (project h x)) =
    ∑ y, (entries p S y - entries q S y) * f y
  rw [sum_lift h]
  exact sum_congr rfl fun y _ => by rw [signed_fiber p q h y]

theorem mean_lift (hq : ∀ W x, 0 < entries q W x) (h : S ⊆ V) (f : (↥S → A) → ℝ) :
    (table q hq V).mean (fun x => f (project h x)) = (table q hq S).mean f := by
  change (∑ x, entries q V x * f (project h x)) = ∑ y, entries q S y * f y
  rw [sum_lift h]
  exact sum_congr rfl fun y _ => congrArg (· * f y) (fiber q.toMeasure h y)

theorem rpow_lift (hq : ∀ W x, 0 < entries q W x) (h : S ⊆ V) (f : (↥S → A) → ℝ)
    (r : ℝ) :
    (table q hq V).mean (fun x => |f (project h x)| ^ r) =
      (table q hq S).mean (fun x => |f x| ^ r) :=
  mean_lift hq h (fun x => |f x| ^ r)

theorem rpow_lift_le_two (hq : ∀ W x, 0 < entries q W x) (h : S ⊆ V)
    {f : (↥S → A) → ℝ} {r : ℝ} (hf : mixtureMoment (record p q S) r f ≤ 1) :
    (table q hq V).mean (fun x => |f (project h x)| ^ r) ≤ 2 := by
  rw [rpow_lift hq h f r]
  calc
    _ ≤ 2 * mixtureMoment (record p q S) r f := by
      change (∑ x, entries q S x * |f x| ^ r) ≤
        2 * (∑ x, (entries p S x + entries q S x) / 2 * |f x| ^ r)
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have hp : 0 ≤ entries p S x := measureReal_nonneg
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ 2 := mul_le_of_le_one_right zero_le_two hf

theorem table_bind (hq : ∀ W x, 0 < entries q W x)
    (hq' : ∀ W x, 0 < entries (K.push q) W x) (h : K.support T ⊆ V) :
    (table q hq V).bind (kernel h) = table (K.push q) hq' T := by
  ext x
  exact Meet.Taylor.push h hq x

theorem transport_rpow (hq : ∀ W x, 0 < entries q W x)
    (hq' : ∀ W x, 0 < entries (K.push q) W x) (h : S ⊆ V) (hK : K.support T ⊆ V)
    {f : (↥S → A) → ℝ} {r : ℝ} (hr : 1 ≤ r) (hf : mixtureMoment (record p q S) r f ≤ 1) :
    (table (K.push q) hq' T).mean (fun y =>
      |((table q hq V).posterior (kernel hK) y).mean (fun x => f (project h x))| ^ r) ≤ 2 := by
  rw [← table_bind hq hq' hK]
  exact (post_rpow (table q hq V) (kernel hK) _ hr).trans (rpow_lift_le_two hq h hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Comparison
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A higher comparison moment also bounds every smaller moment.
Thus a single required order works throughout the final comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Finset MeasureTheory Reference
open Selection.Meet (Pair contrast)
open Selection.Meet.Reading (record)

private theorem moment_order (P : Pair) (ht : ∑ x ∈ P.atoms, (P.p x + P.q x)/2 = 1)
    {i j : ℕ} (hi : 0 < i) (hj : i ≤ j) :
    P.moment i ^ (i:ℝ)⁻¹ ≤ P.moment j ^ (j:ℝ)⁻¹ := by
  let a (x) := (P.p x + P.q x)/2
  let b (x) := |contrast (P.p x) (P.q x)|
  have ha (x) (hx : x ∈ P.atoms) : 0 ≤ a x :=
    div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two
  have hb (x) : 0 ≤ b x := abs_nonneg _
  have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr (hi.trans_le hj)
  have h : 1 ≤ (j:ℝ)/i := (one_le_div hi').mpr (Nat.cast_le.mpr hj)
  have hu : P.moment i ^ ((j:ℝ)/i) ≤ P.moment j := by
    have hx := (convexOn_rpow h).map_sum_le (t := P.atoms) (w := a)
      (p := fun x => b x ^ i) ha ht (fun x _ => pow_nonneg (hb x) _)
    simp only [smul_eq_mul] at hx
    refine hx.trans_eq (sum_congr rfl fun x _ => ?_)
    have he : (b x ^ i) ^ ((j:ℝ)/i) = b x ^ j := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (hb x),show (i:ℝ)*(j/i) = j by field_simp,Real.rpow_natCast]
    rw [he]
  have hz : 0 ≤ P.moment i := sum_nonneg fun x hx => mul_nonneg (ha x hx) (pow_nonneg (hb x) _)
  have hw := Real.rpow_le_rpow (Real.rpow_nonneg hz _) hu (inv_nonneg.mpr hj'.le)
  rw [← Real.rpow_mul hz,show (j:ℝ)/i*(j:ℝ)⁻¹ = (i:ℝ)⁻¹ by field_simp] at hw
  exact hw

theorem distance_lower {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {i j a : ℕ} (hi : 0 < i) (hj : i ≤ j) :
    distance i a p q ≤ distance j a p q := by
  refine ciSup_le fun n => le_ciSup_of_le (Report.bounded j a p q) n ?_
  refine div_le_div_of_nonneg_right (moment_order (record p q (box n)) ?_ hi hj) (by positivity)
  simp only [record,← sum_div,sum_add_distrib,Meet.Reading.total]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

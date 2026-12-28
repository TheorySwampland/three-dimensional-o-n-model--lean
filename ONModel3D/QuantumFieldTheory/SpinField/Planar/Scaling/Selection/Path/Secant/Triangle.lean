module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Order
public import Mathlib.Analysis.Analytic.CPolynomialDef

/-! The literal translation of a finite polynomial is a triangle of
coefficients. No analytic hypothesis on the source series is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Finset FormalMultilinearSeries

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem triangle (p : FormalMultilinearSeries ℝ X E) (m : ℕ) (y z : X) :
    p.partialSum (m+1) (y+z) =
      ∑ j ∈ range (m+1), (p.changeOriginSeries j).partialSum (m+1-j) y (fun _ => z) := by
  let q : FormalMultilinearSeries ℝ X E := fun n => if n < m+1 then p n else 0
  have hq (n : ℕ) (hn : m+1 ≤ n) : q n = 0 := ite_eq_right (not_lt.mpr hn)
  have he : q.sum = p.partialSum (m+1) := by
    funext x
    rw [q.sum_of_finite hq]
    exact sum_congr rfl fun n hn => by rw [show q n = p n from ite_eq_left (mem_range.mp hn)]
  rw [← he, ← q.changeOrigin_eval_of_finite hq,
    (q.changeOrigin y).sum_of_finite (fun _ => q.changeOrigin_finite_of_finite hq)]
  refine sum_congr rfl fun j _ => ?_
  rw [changeOrigin, q.changeOriginSeries_sum_eq_partialSum_of_finite hq]
  have ht : (q.changeOriginSeries j).partialSum (m+1-j) y =
      (p.changeOriginSeries j).partialSum (m+1-j) y := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hj : q (j+i) = p (j+i) := ite_eq_left (by omega)
    simp only [changeOriginSeries, changeOriginSeriesTerm, hj]
  rw [ht]

theorem difference (p : FormalMultilinearSeries ℝ X E) (m : ℕ) (y z : X) :
    p.partialSum (m+1) (y+z) - p.partialSum (m+1) y =
      ∑ j ∈ range m, (p.changeOriginSeries (j+1)).partialSum (m-j) y (fun _ => z) := by
  have hz := triangle p m y 0
  rw [add_zero, sum_range_succ'] at hz
  have hv (j : ℕ) : (p.changeOriginSeries (j+1)).partialSum (m+1-(j+1)) y
      (fun _ => 0) = 0 := ((p.changeOriginSeries (j+1)).partialSum _ y).map_coord_zero 0 rfl
  simp only [hv, sum_const_zero, zero_add] at hz
  have h0 : (fun _ : Fin 0 => z) = fun _ => (0 : X) := Subsingleton.elim _ _
  rw [triangle, sum_range_succ', hz, h0, add_sub_cancel_right]
  simp only [Nat.succ_sub_succ_eq_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

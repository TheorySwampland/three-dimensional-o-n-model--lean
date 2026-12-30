module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Finite.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast
import Mathlib.Tactic.Ring

/-! The conditional average in a reset is the forecast on the common record,
except on rows of zero weight in the conditional product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Planar.Recovery.Plane
open Equator.Plane (data)
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (v)

open Critical (Spacing)
open Finset MeasureTheory
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Collar (predicted)
open Planar.Recovery.Plane.Arm.Product.Reset (forecast_congr rest_mono split_test)
open scoped Classical

variable (β : ℕ → Length.Band)

variable (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (f : Law.FunctionSpace) (p : Index)

theorem average_rest {x y : Law.Words p} (h : rest (Law.bits a X p) x = rest (Law.bits a X p) y) :
    average β a X Y f p x = average β a X Y f p y := by
  unfold average
  rw [h]

include hd in
private theorem reference_eq (w : Law.Words p) : Law.reference β a X Y p w =
    UniqueCFT.Entropy.weight (data (Surface.sample (β p.1) p.2.1)) (rest (Law.bits a X p) w) *
      v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) w^2 := by
  rw [v, Hole.Assembly.single_sq]
  exact Planar.Recovery.Plane.Arm.Law.splitWeight_factor (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Y p)
    (Law.bits_disjoint a X Y p hd) w

private theorem normal (w : Law.Words p) :
    (∑ y : Law.Words p, if rest (Law.bits a X p) y = rest (Law.bits a X p) w then
      v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) y^2 else 0) = 1 := by
  have hD : Disjoint (Law.bits a X p) (Patch.total p \ (Law.bits a X p ∪ Law.bits a Y p)) :=
    disjoint_left.mpr fun k hk hW => (mem_sdiff.mp hW).2 (mem_union_left _ hk)
  have hn : Hole.Project.FiberNormalized (rest (Law.bits a X p))
      (v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p)) :=
    Hole.Assembly.single_normal (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) sdiff_subset hD
  exact hn (rest (Law.bits a X p) w)

include hd in
/-- Under the conditional product law the average has the same tests as
the function on the record outside the hole. -/
theorem average_test (g : Law.Words p → ℝ)
    (hg : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g x = g y) :
    (∑ w, Law.reference β a X Y p w * (g w * average β a X Y f p w)) =
      ∑ w, Law.reference β a X Y p w * (g w * f p w) := by
  let amp (y : Law.Words p) := v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) y
  let m (y : Law.Words p) := UniqueCFT.Entropy.weight (data (Surface.sample (β p.1) p.2.1)) (rest (Law.bits a X p) y)
  have h₁ (w : Law.Words p) : Law.reference β a X Y p w * (g w * average β a X Y f p w) =
      ∑ y : Law.Words p, if rest (Law.bits a X p) w = rest (Law.bits a X p) y then
        amp w^2 * (m y * g y * (amp y^2 * f p y)) else 0 := by
    rw [reference_eq β a X Y hd p w, average, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : rest (Law.bits a X p) w = rest (Law.bits a X p) y
    · rw [ite_eq_left h, ite_eq_left h, hg w y h, show UniqueCFT.Entropy.weight (data (Surface.sample (β p.1) p.2.1))
        (rest (Law.bits a X p) w) = m y from congrArg _ h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  simp only [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (∑ w : Law.Words p, if rest (Law.bits a X p) w = rest (Law.bits a X p) y then amp w^2 else 0) *
        (m y * g y * (amp y^2 * f p y)) := by
      rw [sum_mul]
      refine sum_congr rfl fun w _ => ?_
      split_ifs
      · rfl
      · exact (zero_mul _).symm
    _ = _ := by
      rw [normal β a X Y p y, one_mul, reference_eq β a X Y hd p y]
      ring

theorem predicted_rest {D : Set ℂ} {x y : Law.Words p} (h : rest (Law.bits a D p) x = rest (Law.bits a D p) y) :
    predicted β a D f p x = predicted β a D f p y := by
  rw [predicted, predicted, h]

include hd in
theorem predicted_test (hf : ∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → f p x = f p y)
    (g : Law.Words p → ℝ) (hg : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g x = g y) :
    (∑ w, Law.reference β a X Y p w * (g w * predicted β a (X ∪ Y) f p w)) =
      ∑ w, Law.reference β a X Y p w * (g w * f p w) := by
  have hXY := union_subset (Law.bits_le a X p) (Law.bits_le a Y p)
  refine Eq.trans (sum_congr rfl fun w _ => ?_)
    (split_test (data (Surface.sample (β p.1) p.2.1)) hXY (Law.bits_disjoint a X Y p hd) (f p) g hf hg)
  rw [predicted]
  exact congrArg (fun s => Law.reference β a X Y p w * (g w * s))
    (forecast_congr (data (Surface.sample (β p.1) p.2.1)) (Law.bits_union a X Y p) (Law.bits_le a (X ∪ Y) p) hXY (f p) w)

include hd in
theorem average_predicted (hf : ∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → f p x = f p y)
    (w : Law.Words p) :
    average β a X Y f p w * √(Law.reference β a X Y p w) =
      predicted β a (X ∪ Y) f p w * √(Law.reference β a X Y p w) := by
  let g (w : Law.Words p) := average β a X Y f p w - predicted β a (X ∪ Y) f p w
  have hg : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g x = g y := fun x y h =>
    congrArg₂ (· - ·) (average_rest β a X Y f p h)
      (predicted_rest β a f p (rest_mono p (by rw [Law.bits_union]; exact subset_union_left) h))
  have h := (average_test β a X Y hd f p g hg).trans (predicted_test β a X Y hd f p hf g hg).symm
  have hz : (∑ w, Law.reference β a X Y p w * g w^2) = 0 := by
    rw [← sub_eq_zero.mpr h, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have hw := (sum_eq_zero_iff_of_nonneg fun w _ =>
    mul_nonneg (Law.reference_nonneg β a X Y p w) (sq_nonneg _)).mp hz w (mem_univ w)
  rcases mul_eq_zero.mp hw with h | h
  · rw [h, Real.sqrt_zero, mul_zero, mul_zero]
  · rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end

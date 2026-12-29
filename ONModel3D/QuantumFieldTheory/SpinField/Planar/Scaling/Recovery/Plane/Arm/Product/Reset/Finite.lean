module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import Mathlib.Tactic.Ring

/-! Moving the split-law amplitude through a clipped projection yields
the weighted conditional sum on each row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Finite

open Finset MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open scoped Classical

variable {α : Type} [DecidableEq α] {D X Y Z : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D)

theorem sqrt_splitWeight (hY : Y ⊆ D) (hd : Disjoint X Y) (x : UniqueCFT.Entropy.Pattern D) :
    Real.sqrt (Law.splitWeight μ X Y x) =
      Real.sqrt (UniqueCFT.Entropy.weight μ (rest X x)) * v μ hX Y x := by
  rw [Law.splitWeight_factor μ hX hY hd, Real.sqrt_mul (weight_nonneg μ (rest X x))]
  rfl

theorem row_identity (hY : Y ⊆ D) (hZ : Z ⊆ D) (hd : Disjoint X Y)
    (f : UniqueCFT.Entropy.Pattern D → ℂ) (x : UniqueCFT.Entropy.Pattern D) :
    (∑ y : UniqueCFT.Entropy.Pattern D, (clip μ hX hZ Y x : ℂ) * Hole.Project.entries D X (u μ hX hZ) x y *
      (clip μ hX hZ Y y : ℂ) * (Real.sqrt (Law.splitWeight μ X Y y) : ℂ) * f y) =
      (Real.sqrt (Law.splitWeight μ X Y x) : ℂ) * (factor μ hX hZ Y x : ℂ) *
        ∑ y : UniqueCFT.Entropy.Pattern D, if rest X x = rest X y then
          ((v μ hX Y y ^ 2 : ℝ) : ℂ) * (factor μ hX hZ Y y : ℂ) * f y else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Hole.Project.entries_apply]
  by_cases he : rest X x = rest X y
  · rw [ite_eq_left he, ite_eq_left he, sqrt_splitWeight μ hX hY hd x, sqrt_splitWeight μ hX hY hd y, ← he]
    have hx := congrArg Complex.ofReal (clip_mul μ hX hZ Y x)
    have hy := congrArg Complex.ofReal (clip_mul μ hX hZ Y y)
    simp only [Complex.ofReal_mul] at hx hy
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    calc
      _ = ((clip μ hX hZ Y x : ℂ) * (u μ hX hZ x : ℂ)) *
          ((clip μ hX hZ Y y : ℂ) * (u μ hX hZ y : ℂ)) *
          ((Real.sqrt (UniqueCFT.Entropy.weight μ (rest X x)) : ℂ) * (v μ hX Y y : ℂ)) * f y := by
        ring
      _ = _ := by rw [hx, hy]; ring
  · simp [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Finite
end

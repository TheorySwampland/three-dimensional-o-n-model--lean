module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Definition
import Mathlib.Tactic.Ring

/-! The matrix kernel of a hole projection evaluates pairs of labels
with equal retained coordinates. Its symmetrized quadratic form is the
square-root-weighted two-copy cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project

open Matrix Finset MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light.Wave (rest full)
open scoped InnerProductSpace

private theorem sum_fiber {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [DecidableEq X]
    (e : A ≃ X × Y) (k : A → X) (hk : ∀ p, k p = (e p).1) (v : A → A → ℝ) :
    (∑ p : A, ∑ q : A, if k p = k q then v p q else 0) =
      ∑ x : X, ∑ y : Y, ∑ z : Y, v (e.symm (x,y)) (e.symm (x,z)) := by
  rw [← e.symm.sum_comp (fun p => ∑ q : A, if k p = k q then v p q else 0),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← e.symm.sum_comp (fun q => if k (e.symm (x,y)) = k q then v (e.symm (x,y)) q else 0),
    Fintype.sum_prod_type]
  simp only [hk, Equiv.apply_symm_apply, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true]

private theorem row_quadratic {Y : Type} [Fintype Y] (h a : Y → ℝ) :
    (∑ y : Y, ∑ z : Y, (h y - h z)^2 * a y * a z) =
      2 * ((∑ y : Y, ∑ z : Y, h y^2 * a y * a z) -
        ∑ y : Y, ∑ z : Y, (h y * h z) * a y * a z) := by
  have hswap : (∑ y : Y, ∑ z : Y, h z^2 * a y * a z) =
      ∑ y : Y, ∑ z : Y, h y^2 * a y * a z := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hdouble : (∑ y : Y, ∑ z : Y, 2 * ((h y * h z) * a y * a z)) =
      2 * ∑ y : Y, ∑ z : Y, (h y * h z) * a y * a z := by
    simp only [mul_sum]
  calc
    _ = ∑ y : Y, ∑ z : Y,
        (h y^2 * a y * a z + h z^2 * a y * a z - 2*((h y * h z) * a y * a z)) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib]
      rw [hswap, hdouble]
      ring

variable {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {D Y : Finset α} (u : Pattern D → ℝ)

private theorem inner_read_T_read (f g : Pattern D → ℝ) :
    (inner ℂ (read μ D f) (T D Y u (read μ D g))).re =
      ∑ p : Pattern D, ∑ q : Pattern D,
        if rest Y p = rest Y q then
          (f p * g q) * (u p * Real.sqrt (weight μ p)) * (u q * Real.sqrt (weight μ q))
        else 0 := by
  have he : inner ℂ (read μ D f) (T D Y u (read μ D g)) =
      ((∑ p : Pattern D, ∑ q : Pattern D,
        if rest Y p = rest Y q then
          (f p * g q) * (u p * Real.sqrt (weight μ p)) * (u q * Real.sqrt (weight μ q))
        else 0 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [T, ofLp_toEuclideanCLM, mulVec, dotProduct, Pi.star_apply, read_apply,
      Complex.star_def, Complex.conj_ofReal]
    rw [sum_mul, Complex.ofReal_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hpq : rest Y p = rest Y q
    · simp only [entries_apply, hpq, ite_true, Complex.ofReal_mul]
      ring
    · simp [entries_apply, hpq]
  rw [he, Complex.ofReal_re]

private theorem inner_read_T_read_split
    (e : Pattern D ≃ Pattern (D \ Y) × Pattern Y) (he : ∀ p, rest Y p = (e p).1)
    (f g : Pattern D → ℝ) :
    (inner ℂ (read μ D f) (T D Y u (read μ D g))).re =
      ∑ x : Pattern (D \ Y), ∑ y : Pattern Y, ∑ z : Pattern Y,
        (f (e.symm (x,y)) * g (e.symm (x,z))) *
          (u (e.symm (x,y)) * Real.sqrt (weight μ (e.symm (x,y)))) *
          (u (e.symm (x,z)) * Real.sqrt (weight μ (e.symm (x,z)))) := by
  rw [inner_read_T_read]
  exact sum_fiber e (rest Y) he _

theorem rootCost_eq_of_equiv
    (e : Pattern D ≃ Pattern (D \ Y) × Pattern Y) (he : ∀ p, rest Y p = (e p).1)
    (f : Pattern D → ℝ) (hu : ∀ p, 0 ≤ u p) :
    Variance.rootCost (fun x y => weight μ (e.symm (x,y)))
        (fun x y => u (e.symm (x,y)) ^ 2) (fun x y => f (e.symm (x,y))) =
      2 * ((inner ℂ (read μ D (fun p => f p ^ 2)) (T D Y u (full μ D))).re -
        (inner ℂ (read μ D f) (T D Y u (read μ D f))).re) := by
  have hs (p : Pattern D) :
      Real.sqrt (weight μ p * u p ^ 2) = u p * Real.sqrt (weight μ p) := by
    rw [Real.sqrt_mul (weight_nonneg μ p), Real.sqrt_sq (hu p), mul_comm]
  rw [← read_one μ D, inner_read_T_read_split μ u e he, inner_read_T_read_split μ u e he]
  simp only [Variance.rootCost, hs, mul_one]
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun x _ => row_quadratic (fun y => f (e.symm (x,y)))
    (fun y => u (e.symm (x,y)) * Real.sqrt (weight μ (e.symm (x,y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project
end

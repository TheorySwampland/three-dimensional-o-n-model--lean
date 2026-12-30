module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy
import Mathlib.Tactic.Ring

/-! Conditional mutual information bounds the squared error of resetting the vacuum
inside a hole using only the buffer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Finset MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time.Light.Wave
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Hole.Assembly (single single_normal)
open Planar.Recovery.Plane.Hole.Project (T)

variable {α : Type} [DecidableEq α] {D Y Z : Finset α}

open Equator.Prior.Square (shannon)

private theorem amplitude_fixed {u : Pattern D → ℝ} (hu : Hole.Project.Normalized D Y u)
    (f : Pattern (D \ Y) → ℝ) :
    let v : EuclideanSpace ℂ (Pattern D) := WithLp.toLp 2 fun p => ((f (rest Y p) * u p : ℝ) : ℂ)
    T D Y u v = v := by
  intro v
  refine PiLp.ext fun p => ?_
  have hsum : (∑ q : Pattern D, ((if rest Y q = rest Y p then u q ^ 2 else 0 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hu (rest Y p)
  rw [Hole.Project.T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc
    _ = ∑ q : Pattern D, v.ofLp p * ((if rest Y q = rest Y p then u q ^ 2 else 0 : ℝ) : ℂ) := by
      refine sum_congr rfl fun q _ => ?_
      rw [Hole.Project.entries_apply]
      by_cases h : rest Y q = rest Y p
      · rw [ite_eq_left h.symm, ite_eq_left h]
        simp only [v, h, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Complex.ofReal_zero, mul_zero, zero_mul]
    _ = _ := by rw [← mul_sum, hsum, mul_one]

/-- Error of the rank-one projection on the vacuum, summed over exterior records. -/
theorem reset_cost (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (hd : Disjoint Y Z) :
    ‖full μ D - T D Y (single μ hy hz) (full μ D)‖ ^ 2 ≤
      cmi (shannon μ) Y Z (D \ (Y ∪ Z)) := by
  let P := T D Y (single μ hy hz)
  let q (p : Pattern D) := weight μ (rest Y p) * Hole.Entropy.factor μ hy hz p
  let v : EuclideanSpace ℂ (Pattern D) := WithLp.toLp 2 fun p => (Real.sqrt (q p) : ℂ)
  have hP := Hole.Project.T_isStarProjection (single_normal μ hy hz hd)
  have hfix : P v = v := by
    have h := amplitude_fixed (single_normal μ hy hz hd) (fun b => Real.sqrt (weight μ b))
    simpa only [P, v, q, single, Real.sqrt_mul (weight_nonneg μ _)] using h
  have hc : ‖full μ D - P (full μ D)‖ ≤ ‖full μ D - v‖ := by
    have he : full μ D - P (full μ D) = (1 - P) (full μ D - v) := by
      rw [sub_apply, one_apply_eq_self, map_sub, hfix, sub_sub_sub_cancel_right]
    rw [he]
    exact ((1 - P).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ hP.one_sub))
  have hq : ∑ p, q p = 1 :=
    Hole.Entropy.sum_single_reference μ hy (show Z ⊆ D \ Y from fun _ h =>
      mem_sdiff.mpr ⟨hz h,disjoint_right.mp hd h⟩)
  have he := Hole.Entropy.sum_log_reference μ Y ({()} : Finset Unit) (fun _ => Y) (fun _ => Z)
    (fun _ => hy) (fun _ => hz)
  simp only [sum_singleton, prod_singleton] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_
  calc
    _ = ∑ p : Pattern D, (Real.sqrt (weight μ p) - Real.sqrt (q p)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => ?_
      change ‖(Real.sqrt (weight μ p) : ℂ) - (Real.sqrt (q p) : ℂ)‖ ^ 2 = _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ p : Pattern D, (weight μ p * Real.log (weight μ p / q p) + (q p - weight μ p)) := by
      exact sum_le_sum fun p _ => Hole.Distant.root_bound (weight_nonneg μ p)
        (mul_nonneg (weight_nonneg μ _) (Hole.Entropy.factor_nonneg μ hy hz p))
        (fun hp => mul_pos (hp.trans_le (Hole.Entropy.weight_restrict_le μ sdiff_subset p))
          (Hole.Entropy.factor_pos μ hy hz hp))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, hq, sum_weight, sub_self, add_zero]
      rw [Hole.Entropy.cmi_hole μ hy hz hd]
      unfold q
      rw [he]
      exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end

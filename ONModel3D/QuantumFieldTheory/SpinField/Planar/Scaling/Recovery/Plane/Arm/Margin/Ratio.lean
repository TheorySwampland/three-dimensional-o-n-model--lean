module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Marginal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Divide the retained amplitude by its own vacuum. A zero-mass
record contributes nothing and no reciprocal moment is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter MeasureTheory Finset Matrix
open UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer
open Wave (full restrictBits)
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {α : Type} [DecidableEq α] {F W D : Finset α}
    (μ : ProbabilityMeasure (α → Bool))

/-- The conjugate wavefunction of the local test in probability coordinates. -/
def ratio (x : EuclideanSpace ℂ (Pattern W)) (w : Pattern W) : ℂ :=
  conj (x w) / (Real.sqrt (weight μ w) : ℂ)

omit [DecidableEq α] in
private theorem ratio_le (x : EuclideanSpace ℂ (Pattern W)) (w : Pattern W) :
    weight μ w * ‖ratio μ x w‖^2 ≤ ‖x w‖^2 := by
  rw [ratio,norm_div,RCLike.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (weight_nonneg μ _)]
  by_cases h : weight μ w = 0
  · simp [h]
  exact (mul_div_cancel₀ _ h).le

theorem ratio_bound (hW : W ⊆ D) (x : EuclideanSpace ℂ (Pattern W)) :
    ∑ p : Pattern D, weight μ p * ‖ratio μ x (restrictBits hW p)‖^2 ≤ ‖x‖^2 := by
  rw [Hole.Entropy.sum_weight_mul_restrict μ hW (fun w => ‖ratio μ x w‖^2),
    EuclideanSpace.norm_sq_eq]
  exact sum_le_sum fun w _ => ratio_le μ x w

/-- Test the density against the actual vacuum with the retained
ratio, without inserting any operator on the exterior. -/
def test (hW : W ⊆ D) (x : EuclideanSpace ℂ (Pattern W)) (f : Pattern D → ℝ) :
    EuclideanSpace ℂ (Pattern D) :=
  WithLp.toLp 2 fun p => ratio μ x (restrictBits hW p) * Hole.Project.read μ D f p

theorem test_norm (hW : W ⊆ D) (x : EuclideanSpace ℂ (Pattern W)) {f : Pattern D → ℝ}
    (hf : ∀ p, |f p| ≤ 2) : ‖test μ hW x f‖ ≤ 2 * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (norm_nonneg _))
  rw [mul_pow,EuclideanSpace.norm_sq_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ratio_bound μ hW x) (sq_nonneg 2))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  change ‖ratio μ x (restrictBits hW p) * Hole.Project.read μ D f p‖^2 ≤ _
  rw [norm_mul,Hole.Project.read_apply,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_pow,Real.sq_sqrt (weight_nonneg μ p)]
  have h : (f p)^2 ≤ (2:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf p) 2
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (weight_nonneg μ p)) (sq_nonneg _)).trans_eq (by ring)

theorem test_pair (hW : W ⊆ D) (x : EuclideanSpace ℂ (Pattern W)) (f : Pattern D → ℝ) :
    inner ℂ (full μ D) (test μ hW x f) =
      ∑ p : Pattern D, weight μ p • (ratio μ x (restrictBits hW p) * (f p : ℂ)) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [RCLike.inner_apply,Complex.real_smul]
  change ratio μ x (restrictBits hW p) * ((f p * Real.sqrt (weight μ p) : ℝ) : ℂ) *
    conj (Real.sqrt (weight μ p) : ℂ) = _
  rw [Complex.conj_ofReal,Complex.ofReal_mul]
  have he : (Real.sqrt (weight μ p) : ℂ)^2 = (weight μ p : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (weight_nonneg μ p)]
  linear_combination (ratio μ x (restrictBits hW p) * (f p : ℂ)) * he

theorem lift_pair (hW : W ⊆ D) (q : Pattern (W \ F) → Pattern (D \ W) → ℝ)
    (x : EuclideanSpace ℂ (Pattern W)) (f : Pattern D → ℝ) :
    inner ℂ (retainedLift hW q x) (Hole.Project.read μ D f) =
      inner ℂ (retainedLift hW q (full μ W)) (test μ hW x f) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  let e := Mutual.subsetSplit hW
  refine sum_congr rfl fun p _ => ?_
  rw [RCLike.inner_apply,RCLike.inner_apply]
  let t := Real.sqrt (q (Wave.rest F (e p).1) (e p).2)
  let w := restrictBits hW p
  change Hole.Project.read μ D f p * conj (x w * (t:ℂ)) =
    ratio μ x w * Hole.Project.read μ D f p *
      conj ((Real.sqrt (weight μ w) : ℂ) * (t:ℂ))
  by_cases hp : weight μ p = 0
  · simp only [Hole.Project.read_apply,hp,Real.sqrt_zero,mul_zero,Complex.ofReal_zero,zero_mul]
  have hw : 0 < weight μ w :=
    (lt_of_le_of_ne (weight_nonneg μ p) (Ne.symm hp)).trans_le
      (Hole.Entropy.weight_restrict_le μ hW p)
  have hne : (Real.sqrt (weight μ w) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
  rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,ratio]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end

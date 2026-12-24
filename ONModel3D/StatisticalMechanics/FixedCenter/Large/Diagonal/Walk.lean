module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Cone
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.System
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A solution of the linear system is the sum over closed walks from the site of
the field. A step from `x` to `y` integrates the radius at `x` and moves no charge or one
unit of charge across the edge, uniform-phase-diagram/arm/diagonal.md, lines 36–70. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory Filter
open scoped Topology

variable {V : Type} [DecidableEq V]

/-- The operator of one step. -/
def letter (p : V × V) : Word V := rad p.1 * move p.1 p.2

/-- A polynomial in the steps as a polynomial in the operators. -/
def word : MvPolynomial (V × V) ℝ →ₐ[ℝ] Word V := MvPolynomial.aeval letter

variable [Fintype V]

/-- The generating polynomial of the walks of length `n` from `x` to `g`. -/
def walk (B : V → V → ℝ) (g : V) : ℕ → V → MvPolynomial (V × V) ℝ
  | 0, x => if x = g then 1 else 0
  | n + 1, x => ∑ y, MvPolynomial.C (B x y) * (MvPolynomial.X (x, y) * walk B g n y)

variable {B : V → V → ℝ} {g : V}

theorem act_walk_succ (n : ℕ) (x : V) (F : Field V) :
    act (word (walk B g (n + 1) x)) F =
      shrink x (∑ y, B x y • act (move x y) (act (word (walk B g n y)) F)) := by
  rw [walk, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, map_mul, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    AlgHom.commutes, word, MvPolynomial.aeval_X, letter, map_mul, map_smul, ← act_rad]
  rfl

/-- The sum over walks shorter than `N`. -/
def partialSum (B : V → V → ℝ) (g : V) (F : Field V) (N : ℕ) (x : V) : Field V :=
  ∑ n ∈ Finset.range N, act (word (walk B g n x)) F

theorem partialSum_succ (F : Field V) (N : ℕ) (x : V) :
    partialSum B g F (N + 1) x = (if x = g then F else 0) +
      shrink x (∑ y, B x y • act (move x y) (partialSum B g F N y)) := by
  rw [partialSum, Finset.sum_range_succ', add_comm]
  congr 1
  · rw [walk]
    split_ifs <;> simp
  · simp only [act_walk_succ, ← map_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [partialSum, map_sum, Finset.smul_sum]

theorem partialSum_apply (F : Field V) (N : ℕ) (x : V) (r : V → ℤ) (R : V → ℝ) :
    partialSum B g F (N + 1) x r R = (if x = g then F r R else 0) +
      ∫ s in (0 : ℝ)..R x, s * ∑ y, B x y * (partialSum B g F N y r (update R x s) +
        partialSum B g F N y (r + hop x y) (update R x s)) := by
  rw [partialSum_succ]
  change ((if x = g then F else 0) r) R + _ = _
  congr 1
  · split_ifs <;> rfl
  · rw [shrink_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, act_move]
    rfl

/-- The partial sums with the radius at `g` restored. -/
def approx (B : V → V → ℝ) (g : V) (F : Field V) (N : ℕ) (x : V) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  if x = g then partialSum B g F N g r R else R g * partialSum B g F N x r R

theorem lifted_approx (F : Field V) (N : ℕ) (y : V) (r : V → ℤ) (R : V → ℝ) :
    lifted g (approx B g F N) y r R = R g * partialSum B g F N y r R := by
  unfold lifted approx
  by_cases h : y = g
  · subst h
    simp
  · simp [h]

theorem approx_start (hB : Coupling B) (F : Field V) (N : ℕ) (r : V → ℤ) (R : V → ℝ) :
    approx B g F (N + 1) g r R = F r R + ∫ s in (0 : ℝ)..R g, ∑ y, B g y *
      (approx B g F N y r (update R g s) + approx B g F N y (r + hop g y) (update R g s)) := by
  rw [approx, ite_eq_left rfl, partialSum_apply, ite_eq_left rfl]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y = g
  · subst h
    rw [hB.loop]
    ring
  · simp only [approx, ite_eq_right h, update_self]
    ring

theorem approx_step (F : Field V) (N : ℕ) {x : V} (hx : x ≠ g) (r : V → ℤ) (R : V → ℝ) :
    approx B g F (N + 1) x r R = ∫ s in (0 : ℝ)..R x, s * ∑ y, B x y *
      (lifted g (approx B g F N) y r (update R x s) +
        lifted g (approx B g F N) y (r + hop x y) (update R x s)) := by
  rw [approx, ite_eq_right hx, partialSum_apply, ite_eq_right hx, zero_add,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lifted_approx, lifted_approx, update_of_ne (Ne.symm hx)]
  ring

theorem continuous_approx (F : Field V) (N : ℕ) (x : V) (r : V → ℤ) :
    Continuous (approx B g F N x r) := by
  unfold approx
  split_ifs
  · exact (partialSum B g F N g r).continuous
  · exact (continuous_apply g).mul (partialSum B g F N x r).continuous

omit [Fintype V] in
theorem continuous_lifted {u : V → (V → ℤ) → (V → ℝ) → ℝ} (hu : ∀ x r, Continuous (u x r))
    (y : V) (r : V → ℤ) : Continuous (lifted g u y r) := by
  unfold lifted
  split_ifs
  · exact (continuous_apply g).mul (hu g r)
  · exact hu y r

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end

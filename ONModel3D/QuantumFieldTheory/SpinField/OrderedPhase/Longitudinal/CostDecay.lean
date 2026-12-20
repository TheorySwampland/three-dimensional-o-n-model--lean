module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShellTrace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockTrace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DyadicCell
public import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dyadic squared trace decay, longitudinal-zero/block.md (2), lines 24–34.
Each level contributes at most twice the dimension of the next partition
times the squared operator bound. The residual vanishes at full resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter
open scoped InnerProductSpace Topology

variable {n j k : ℕ} {C : ℝ}

def cellProjection (n j : ℕ) := blockProjection (bucket n j)

theorem isProjection_cellProjection (n j : ℕ) : IsProjection (cellProjection n j) :=
  isProjection_blockProjection (bucket n j)

theorem cellProjection_nested (n : ℕ) (h : j ≤ k) (x : EuclideanSpace ℝ (Cell n)) :
    cellProjection n k (cellProjection n j x) = cellProjection n j x :=
  blockProjection_nested (bucket_nested n h) x

theorem cellProjection_eq_one (h : n ≤ j) : cellProjection n j = 1 :=
  blockProjection_self (bucket_injective h)

theorem cost_cellProjection_eq_zero
    (K : EuclideanSpace ℝ (Cell n) →ₗ[ℝ] EuclideanSpace ℝ (Cell n)) (h : n ≤ j) :
    cost K (cellProjection n j) = 0 := by
  simp [cost, residual, cellProjection_eq_one h]

private theorem trace_cellProjection_le (n j : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Cell n)) (cellProjection n j) ≤
      ((2 : ℝ)^j)^3 := by
  simpa only [cellProjection, card_cell, Nat.cast_pow, Nat.cast_ofNat] using
    trace_blockProjection_le (bucket n j)

theorem cost_cellProjection_le
    {K : EuclideanSpace ℝ (Cell n) →ₗ[ℝ] EuclideanSpace ℝ (Cell n)}
    (h : K.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ)
    (hu : ∀ j, j ≤ n → ∀ x, ⟪x, residual K (cellProjection n j) x⟫_ℝ ≤
      (C / (2 : ℝ)^(2*j)) * ‖x‖^2) (j : ℕ) :
    cost K (cellProjection n j) ≤ 32 * C^2 / (2 : ℝ)^j := by
  rcases le_total j n with hj | hj
  · induction hj using Nat.decreasingInduction with
    | self =>
      rw [cost_cellProjection_eq_zero K le_rfl]
      positivity
    | of_succ i hi ih =>
      refine (cost_step_le h hp (isProjection_cellProjection n i)
        (isProjection_cellProjection n (i+1)) (cellProjection_nested n (Nat.le_succ i))
        (hu i (Nat.le_of_succ_le hi))).trans ?_
      refine (add_le_add ih (mul_le_mul_of_nonneg_left (trace_cellProjection_le n (i+1))
        (by positivity))).trans_eq ?_
      rw [pow_succ, mul_comm 2 i, pow_mul]
      field_simp
      ring
  · rw [cost_cellProjection_eq_zero K hj]
    positivity

theorem tendsto_cost_cellProjection
    {K : ∀ n : ℕ, EuclideanSpace ℝ (Cell n) →ₗ[ℝ] EuclideanSpace ℝ (Cell n)}
    (h : ∀ n, (K n).IsSymmetric) (hp : ∀ n x, 0 ≤ ⟪x, K n x⟫_ℝ)
    (hu : ∀ n j, j ≤ n → ∀ x, ⟪x, residual (K n) (cellProjection n j) x⟫_ℝ ≤
      (C / (2 : ℝ)^(2*j)) * ‖x‖^2) :
    Tendsto (fun p : ℕ × ℕ => cost (K p.2) (cellProjection p.2 p.1))
      (Filter.curry atTop atTop) (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => 32 * C^2 / (2 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht.comp (tendsto_fst.mono_left curry_le_prod))
    (fun p => cost_nonneg (h p.2) (isProjection_cellProjection p.2 p.1))
    (fun p => cost_cellProjection_le (h p.2) (hp p.2) (hu p.2) p.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Model
import Mathlib.Tactic

/-! A fixed group of comparable endpoint magnetizations costs a constant
multiple of the second moment of the weighted magnetization. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Model

open Finset

private theorem weighted {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : Ω → ℝ) :
    (∑ i, w i * f i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * f i)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] using h

variable {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (d : Model I V E) {c : I → ℝ}

private theorem sum_square (s : Finset I) (j : I) :
    (∑ z, d.sourceMass j z * (∑ i ∈ s, c i * d.visit j i z) ^ 2) =
      ∑ i ∈ s, ∑ k ∈ s, c i * c k * ∑ z, d.sourceMass j z * (d.visit j i z * d.visit j k z) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring

variable [Fintype I]

def quadratic (c : I → ℝ) : ℝ := ∑ i, ∑ k, c i * c k * d.q i k

theorem quadratic_nonneg (hc : ∀ i, 0 ≤ c i) : 0 ≤ d.quadratic c :=
  sum_nonneg fun i _ => sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hc i) (hc k)) (d.q_nonneg _ _)

theorem subset_quadratic (hc : ∀ i, 0 ≤ c i) (s : Finset I) :
    (∑ i ∈ s, ∑ k ∈ s, c i * c k * d.q i k) ≤ d.quadratic c := by
  have h0 (i k) := mul_nonneg (mul_nonneg (hc i) (hc k)) (d.q_nonneg i k)
  exact (sum_le_sum fun i _ => sum_le_univ_sum_of_nonneg (h0 i)).trans
    (sum_le_univ_sum_of_nonneg fun i => sum_nonneg fun k _ => h0 i k)

theorem sum_pair_le (hc : ∀ i, 0 ≤ c i) (j : I) :
    ∑ i, c i * d.q i j ≤ Real.sqrt (d.quadratic c) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (d.q_triangle i k j) (mul_nonneg (hc _) (hc _))

theorem sum_class_le (hc : ∀ i, 0 ≤ c i) (j : I) (s : Finset I)
    (h : ∀ i ∈ s, ∀ k ∈ s, d.p i ≤ 4 * d.p k) :
    ∑ i ∈ s, c i * (d.p i * d.q i j) ≤ 3 * d.p j * Real.sqrt (d.quadratic c) := by
  have he : ∑ i ∈ s, c i * (d.p i * d.q i j) =
      ∑ z, d.sourceMass j z * (∑ i ∈ s, c i * d.visit j i z) := by
    simp only [← sum_visit, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hp := d.p_nonneg j
  apply le_of_sq_le_sq _ (by positivity)
  rw [he, mul_pow, Real.sq_sqrt (d.quadratic_nonneg hc)]
  refine (weighted (d.sourceMass_nonneg j) _).trans ?_
  rw [sum_sourceMass, d.sum_square s j]
  calc
    _ ≤ d.p j * (∑ i ∈ s, ∑ k ∈ s, 9 * d.p j * (c i * c k * d.q i k)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => sum_le_sum fun k hk => ?_) hp
      refine (mul_le_mul_of_nonneg_left (d.sum_joint_le j i k (h i hi k hk) (h k hk i hi))
        (mul_nonneg (hc i) (hc k))).trans_eq ?_
      ring
    _ = (3 * d.p j) ^ 2 * (∑ i ∈ s, ∑ k ∈ s, c i * c k * d.q i k) := by
      simp only [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (d.subset_quadratic hc _) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Model

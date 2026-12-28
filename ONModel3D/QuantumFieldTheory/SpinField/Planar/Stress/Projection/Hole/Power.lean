module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Moment

/-!
# Comparison of a block in an external field

The product formula for real characters preserves nonnegative
coefficients, so a reading inequality for all characters propagates
to arbitrary positive orders of a block field and then to its exponential.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

open XY (chargeTest evaluation)

private def coefficient (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Finset Site)
    (v : Circle) (k : ℕ) (p : XY.Charge ↥B) (z : Circle) : ℝ :=
  ∫ σ, source B v σ ^ k * observe (chargeTest p z) σ ∂ν.toMeasure

private theorem coefficient_succ (ν : ProbabilityMeasure (SpinConfiguration 2))
    (B : Finset Site) (v : Circle) (k : ℕ) (p : XY.Charge ↥B) (z : Circle) :
    coefficient ν B v (k+1) p z = ∑ i : ↥B, (1/2 : ℝ) *
      (coefficient ν B v k (p * evaluation i) (z * v⁻¹) +
       coefficient ν B v k (p / evaluation i) (z / v⁻¹)) := by
  let G (u : XY.Charge ↥B) (a : Circle) : Observable :=
    fun σ => source B v σ ^ k * observe (chargeTest u a) σ
  have hi (u a) : Integrable (G u a) ν.toMeasure :=
    (((source_continuous B v).pow k).mul
      (observe (chargeTest u a)).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  let H (i : ↥B) := fun σ => (1/2 : ℝ) *
    (G (p * evaluation i) (z * v⁻¹) σ + G (p / evaluation i) (z / v⁻¹) σ)
  have hH (i : ↥B) : Integrable (H i) ν.toMeasure :=
    ((hi _ _).add (hi _ _)).const_mul _
  have he (σ : SpinConfiguration 2) :
      source B v σ ^ (k+1) * observe (chargeTest p z) σ = ∑ i : ↥B, H i σ := by
    have ht : source B v σ = ∑ i : ↥B, observe (chargeTest (evaluation i) v⁻¹) σ := by
      rw [source, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; rfl
    rw [pow_succ, mul_assoc, ht, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := congrArg (fun U : C(Pattern 2 B, ℝ) => observe U σ)
      (XY.chargeTest_mul p (evaluation i) z v⁻¹)
    change observe (chargeTest p z) σ * observe (chargeTest (evaluation i) v⁻¹) σ =
      1/2 * (observe (chargeTest (p * evaluation i) (z * v⁻¹)) σ +
        observe (chargeTest (p / evaluation i) (z / v⁻¹)) σ) at hm
    unfold H G
    rw [mul_comm _ (observe (chargeTest p z) σ), hm, ← ht]
    ring
  unfold coefficient
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => hH i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold H
  rw [integral_const_mul, integral_add (hi _ _) (hi _ _)]

private theorem coefficient_le {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (h : ∀ (p : XY.Charge ↥B) (z : Circle), readings μ (observe (chargeTest p z)) ≤
      readings ν (observe (chargeTest p 1))) (v : Circle)
    (k : ℕ) (p : XY.Charge ↥B) (z : Circle) :
    coefficient μ B v k p z ≤ coefficient ν B 1 k p 1 := by
  induction k generalizing p z with
  | zero => simpa only [coefficient, readings, pow_zero, one_mul] using h p z
  | succ k ih =>
    rw [coefficient_succ, coefficient_succ]
    simp only [inv_one, mul_one, div_one]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (ih _ _) (ih _ _)) (by norm_num)

theorem soft_le {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (h : ∀ (p : XY.Charge ↥B) (z : Circle), readings μ (observe (chargeTest p z)) ≤
      readings ν (observe (chargeTest p 1))) (ht : 0 ≤ t) (v : Circle) :
    (∫ σ, soft t B v σ ∂μ.toMeasure) ≤ ∫ σ, soft t B 1 σ ∂ν.toMeasure := by
  refine hasSum_le (fun k => mul_le_mul_of_nonneg_left ?_ (by positivity))
    (FixedCenter.Five.Harmonic.exp_series μ.toMeasure (source_continuous B v) t)
    (FixedCenter.Five.Harmonic.exp_series ν.toMeasure (source_continuous B 1) t)
  have he (σ : SpinConfiguration 2) : observe (chargeTest (1 : XY.Charge ↥B) 1) σ = 1 := by
    rw [XY.chargeTest_one]
    rfl
  simpa only [coefficient, he, mul_one] using coefficient_le h v k 1 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end

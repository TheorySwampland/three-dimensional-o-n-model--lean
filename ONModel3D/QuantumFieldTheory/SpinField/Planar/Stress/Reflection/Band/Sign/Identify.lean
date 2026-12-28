module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Alignment

/-! # Griffiths comparison under endpoint identification -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {π : V → V} {x y : E → V} {J L : E → ℝ}

def agreement (π : V → V) (U : Finset V) : V → ℕ :=
  ∑ i ∈ U, bondPower id π i

theorem expansion (π : V → V) (p : V → ℕ) (σ : V → Bool) :
    matchWeight π σ * monomial p σ =
      ∑ U ∈ Finset.univ.powerset, monomial (p + agreement π U) σ := by
  rw [matchWeight, Finset.prod_one_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [monomial_add, agreement, monomial_sum, sign_bond, id_eq, mul_comm]

theorem boltzmann_comp (x y : E → V) (J : E → ℝ) (π : V → V) (σ : V → Bool) :
    boltzmann Finset.univ (bondPower x y) J (σ ∘ π) =
      boltzmann Finset.univ (bondPower (π ∘ x) (π ∘ y)) J σ := by
  simp only [boltzmann, sign_bond, Function.comp_apply]

theorem scaled (x y : E → V) (J : E → ℝ) (hp : ∀ i, π (π i) = π i)
    {p q : V → ℕ} (he : ∀ σ, monomial p (σ ∘ π) = monomial q σ) :
    (∑ τ, matchWeight π τ) * numerator Finset.univ (bondPower (π ∘ x) (π ∘ y)) J q =
      (Fintype.card (V → Bool) : ℝ) * ∑ U ∈ Finset.univ.powerset,
        numerator Finset.univ (bondPower x y) J (p + agreement π U) := by
  have H := match_sum π hp (fun σ =>
    boltzmann Finset.univ (bondPower x y) J σ * monomial p σ)
  simp only [boltzmann_comp x y J π, he] at H
  unfold numerator
  refine H.trans (congrArg _ ?_)
  rw [Finset.sum_comm (s := Finset.univ.powerset)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, expansion, Finset.mul_sum]

theorem scaled_zero (x y : E → V) (J : E → ℝ) (hp : ∀ i, π (π i) = π i) :
    (∑ τ, matchWeight π τ) * numerator Finset.univ (bondPower (π ∘ x) (π ∘ y)) J 0 =
      (Fintype.card (V → Bool) : ℝ) * ∑ U ∈ Finset.univ.powerset,
        numerator Finset.univ (bondPower x y) J (agreement π U) := by
  simpa only [zero_add] using
    scaled x y J hp (p := 0) (q := 0) (fun _ => by simp only [monomial_zero])

theorem identify_le (x y : E → V) (hJ : 0 ≤ J) (hp : ∀ i, π (π i) = π i)
    {p q : V → ℕ} (he : ∀ σ, monomial p (σ ∘ π) = monomial q σ) :
    expectation Finset.univ (bondPower x y) J p ≤
      expectation Finset.univ (bondPower (π ∘ x) (π ∘ y)) J q := by
  rw [expectation, expectation, div_le_div_iff₀ (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _) (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _)]
  apply le_of_mul_le_mul_left _ (match_weight_sum_pos π)
  rw [mul_left_comm, ← mul_assoc (∑ τ, matchWeight π τ), scaled_zero x y J hp, scaled x y J hp he,
    mul_left_comm, mul_assoc (Fintype.card _ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun U _ => ?_
  rw [mul_comm _ (numerator _ _ _ 0)]
  exact numerator_mul_le _ _ _ (fun e _ => hJ e) _ _

theorem identify_partition_mono (x y : E → V) (hJ : 0 ≤ J) (hL : J ≤ L)
    (hp : ∀ i, π (π i) = π i) :
    numerator Finset.univ (bondPower (π ∘ x) (π ∘ y)) J 0 / numerator Finset.univ (bondPower x y) J 0 ≤
    numerator Finset.univ (bondPower (π ∘ x) (π ∘ y)) L 0 / numerator Finset.univ (bondPower x y) L 0 := by
  rw [div_le_div_iff₀ (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _) (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _)]
  apply le_of_mul_le_mul_left _ (match_weight_sum_pos π)
  rw [← mul_assoc, ← mul_assoc _ _ (numerator _ _ J 0), scaled_zero x y J hp,
    scaled_zero x y L hp, mul_assoc, mul_assoc (Fintype.card _ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun U _ => ?_
  exact (div_le_div_iff₀ (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _) (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _)).mp
    (sign_expectation_mono (bondPower x y) hJ hL (agreement π U))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end

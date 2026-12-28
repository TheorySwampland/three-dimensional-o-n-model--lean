module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Coefficient
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Law

/-! Return from unnormalized coefficients to the measure with the
actual Gibbs density. The scalar choice of colour is made independently
at each edge occurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset NonGaussian FixedCenter.Four

variable {I V E : Type} [Fintype E] (g : Bridge.Graph V E)

def likelihood (z : Config V) (w : Bit E → Bool) :=
  ∏ a, if w a then 1 - Real.exp (-(2 * max (interaction g z a) 0))
    else Real.exp (-(2 * max (interaction g z a) 0))

theorem sum_interaction (z : Config V) :
    XY.angleWeight g.charge g.coupling 1 z = Real.exp (∑ a, interaction g z a) := by
  rw [XY.angleWeight, Fintype.sum_prod_type]
  refine congrArg Real.exp (sum_congr rfl fun e _ => ?_)
  change g.coupling e * XY.re (z (g.left e) / z (g.right e) * 1) = _
  rw [mul_one]
  simp only [interaction, ← Finset.mul_sum]
  refine congrArg (g.coupling e * ·) ?_
  have h := pair_sum_apply false (g.left e) (g.right e) z
  simp only [ContinuousMap.sum_apply, pair_apply, dual_real, form_real] at h
  apply Complex.ofReal_injective
  rw [← h, Complex.ofReal_sum]
  exact sum_congr rfl fun c _ => by simp [weight, size]

theorem likelihood_density (z : Config V) (w : Bit E → Bool) :
    likelihood g z w * XY.angleWeight g.charge g.coupling 1 z =
      ∏ a, Coin.mass (interaction g z a) (w a) := by
  rw [sum_interaction, Real.exp_sum, mul_comm, likelihood, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => (Coin.mass_eq _ _).symm

variable [Fintype I] [Fintype V] [DecidableEq E]

theorem law_bound (d : I → Fin 2) (p q : I → V) {A : Finset (Bit E → Bool)}
    (hA : ∀ w ∈ A, Safe g d p q w) :
    (∑ w ∈ A, ∫ z, realWord d p q z * likelihood g z w ∂Word.law g.charge g.coupling) ≤
      ∫ z, (source true d p q z).re ∂Word.law g.charge g.coupling := by
  simp only [Word.integral_law, XY.angleAverage, ← sum_div, mul_assoc, likelihood_density]
  refine div_le_div_of_nonneg_right ?_ (XY.partition_pos _ _ _).le
  simp_rw [sum_interaction]
  exact density g d p q hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end

module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume

/-! The real two-point function left by the first marked bridge. The three
ways to assign the other ends give a linear identity with multiplicities,
even when labels occupy the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Removal

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Bridge.Graph I E} {q : I → ℝ}

theorem follow (hq : 0 ≤ q) (a b x y : I) :
    Bond.four g q a x b y =
      (∫ t, response g (t 0) x y ∂Marked.law g q a b) +
      ∫ t, response g (t 0) x b ∂Marked.law g q a y := by
  rw [Bond.four, add_comm (Pi.single a 1)]
  exact Chain.Adaptive.pair_follow g hq x a b y

theorem pair (hq : 0 ≤ q) (a b x y : I) :
    2 * (∫ t, response g (t 0) x y ∂Marked.law g q a b) =
      Bond.four g q a x b y + Bond.four g q a y b x - Bond.four g q a b x y := by
  rw [follow hq a b x y, follow hq a b y x, follow hq a x b y]
  simp only [response_comm g _ y x, response_comm g _ b x, response_comm g _ b y]
  ring

theorem four_self (hq : 0 ≤ q) (a x y : I) :
    Bond.four g q a x a y = q a * response g q x y := by
  simp only [Bond.four, Sector.residual_eq, Sector.ratePower_add, XY.Current.ratePower_single,
    Function.comp_apply, pow_one, XY.Current.monomial_mul, XY.Current.monomial_single,
    mul_div_mul_left_eq_div, response]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hq a), mul_assoc]

theorem diagonal (hq : 0 ≤ q) (a : I) :
    2 * (∫ t, t 0 a ∂Marked.law g q a a) = q a ^ 2 := by
  have he : (∫ t, t 0 a ∂Marked.law g q a a) =
      ∫ t, response g (t 0) a a ∂Marked.law g q a a :=
    integral_congr_ae ((Marked.law_bound g a a hq).mono fun _ h => (response_self g h.1 a).symm)
  rw [he, pair hq, four_self hq, response_self g hq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Removal
end

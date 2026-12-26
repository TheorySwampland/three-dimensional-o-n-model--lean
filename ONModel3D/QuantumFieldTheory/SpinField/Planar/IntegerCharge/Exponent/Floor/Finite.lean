module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Union
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Hit

/-! Disjoint bridge words contribute to the first pairing of the
four-point function. A union bound charges every intersecting pair
to a common site visited by both bridges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian NonGaussian.Bridge MeasureTheory
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

private theorem remaining (g : Bridge.Graph I E) (a b c d : I) :
    (∫ t, response g (t 0) c d ∂Marked.law g 1 a b) ≤
      fourier g.charge g.coupling (evaluation a * evaluation c / (evaluation b * evaluation d)) := by
  have hp := Chain.Adaptive.pair_follow g (q := 1) zero_le_one c a b d
  simp only [Sector.residual_one, Current.monomial_mul, Current.monomial_single, pow_one] at hp
  rw [mul_comm (evaluation a), hp]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => response_nonneg ..)

theorem finite (g : Bridge.Graph I E) (a b c d : I) :
    response g 1 a b * response g 1 c d ≤
      fourier g.charge g.coupling (evaluation a * evaluation c / (evaluation b * evaluation d)) +
        ∑ x : I, pairResponse g 1 a b x * pairResponse g 1 c d x := by
  have hp (x : I) : 0 ≤ pairResponse g 1 a b x * pairResponse g 1 c d x :=
    mul_nonneg (pairResponse_nonneg g zero_le_one a b x) (pairResponse_nonneg g zero_le_one c d x)
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun x _ => hp x
  have hf := fourier_nonneg g.charge g.nonneg
    (evaluation a * evaluation c / (evaluation b * evaluation d))
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hf hsum)).mp
  rw [ENNReal.ofReal_mul (response_nonneg ..), ENNReal.ofReal_add hf hsum,
    ENNReal.ofReal_sum_of_nonneg fun x _ => hp x]
  refine (union_bound g a b c d).trans (add_le_add ?_ (Finset.sum_le_sum fun x _ => ?_))
  · exact (separate g a b c d).trans (ENNReal.ofReal_le_ofReal (remaining g a b c d))
  rw [ENNReal.ofReal_mul (pairResponse_nonneg g zero_le_one ..)]
  exact mul_le_mul (hit_le g a b x) (hit_le g c d x) bot_le bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

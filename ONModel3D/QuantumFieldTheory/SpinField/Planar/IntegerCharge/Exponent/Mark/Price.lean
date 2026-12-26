module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Extract

/-! For every ordering of the three marks, extracting the remaining
bridge gives the corresponding charge bound. The sum counts labelled
orders even when some of the sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory
open StatisticalMechanics.PhaseDiagram.XY (fourier)
open StatisticalMechanics.PhaseDiagram.XY.Current (monomial_mul monomial_single)
open Bridge.Occupation (unit double)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (x t u v : I)

private theorem triple_residual (y z w : I) :
    Sector.residual g 1 (double y + double w + unit u) (double z + unit x + unit v + unit t) =
      fourier g.charge g.coupling (triple x t u v y z w) := by
  rw [Sector.residual_comm, Sector.residual_one]
  simp only [double, unit, monomial_mul, monomial_single, pow_one, triple, pow_two]
  congr 2
  ac_rfl

theorem price_bound (f : Fin 3 → I) {B : ℝ}
    (hb : ∀ σ : Equiv.Perm (Fin 3),
      fourier g.charge g.coupling (triple x t u v (f (σ 0)) (f (σ 1)) (f (σ 2))) ≤ B) :
    (∫ s, price g x v f (s 0) ∂Marked.law g 1 u t) ≤ 6 * B := by
  have hcard : (∑ _ : Equiv.Perm (Fin 3), B) = 6 * B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
  unfold price rest
  rw [integral_finsetSum _ fun _ _ => Chain.integrable_end g zero_le_one u t
    (Sector.continuous_residual g _ _)]
  refine le_trans (Finset.sum_le_sum fun σ _ => ?_) hcard.le
  refine (read_one g u t _ _).trans ?_
  rw [triple_residual]
  exact hb σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

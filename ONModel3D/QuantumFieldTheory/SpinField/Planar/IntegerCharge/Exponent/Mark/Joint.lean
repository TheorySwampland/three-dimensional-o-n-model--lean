module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Extract
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing

/-! Follow the leg at u. The two labelled choices x and t leave
a double mark on the remaining bridge. Only the term ending at v
is bounded by restoring the original radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory
open StatisticalMechanics.PhaseDiagram.XY (evaluation fourier)
open StatisticalMechanics.PhaseDiagram.XY.Current (monomial_mul)
open Bridge.Occupation (unit double charge_unit charge_double)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

private theorem marked_pair (a b c v y : I) :
    (∫ s, Sector.residual g (s 0) (double y) (unit c + unit v) ∂Marked.law g 1 a b) =
      ∫ s, pairResponse g (s 0) v c y ∂Marked.law g 1 a b := by
  apply integral_congr_ae
  filter_upwards [Marked.law_bound g a b (q := 1) zero_le_one] with s hs
  rw [Sector.residual_comm]
  exact Sector.residual_pair g hs.1 v c y

private theorem restore (u v : I) (p n : I → ℕ) :
    (∫ s, Sector.residual g (s 0) p n ∂Marked.law g 1 u v) ≤
      response g 1 u v * Sector.residual g 1 p n := by
  have hq : (0 : I → ℝ) ≤ 1 := zero_le_one
  have := Marked.law_finite g u v hq
  have hi := Chain.integrable_end g hq u v (Sector.continuous_residual g p n)
  refine (integral_mono_ae hi (integrable_const (Sector.residual g 1 p n))
    ((Marked.law_bound g u v hq).mono fun _ hs => Sector.residual_mono g hs.2 p n)).trans_eq ?_
  rw [integral_const, smul_eq_mul, Marked.law_real g u v hq]

theorem joint (x t u v y : I) :
    fourier g.charge g.coupling (dipole x t u v y) ≤
      (∫ s, pairResponse g (s 0) v x y ∂Marked.law g 1 u t) +
      (∫ s, pairResponse g (s 0) v t y ∂Marked.law g 1 u x) +
      response g 1 u v * fourier g.charge g.coupling
        (evaluation x * evaluation t / (evaluation y * evaluation y)) := by
  have he := read_three g u t x v (double y)
  rw [add_comm (unit t) (unit x), Sector.residual_comm g 1, Sector.residual_one] at he
  simp only [monomial_mul, charge_unit, charge_double] at he
  rw [dipole, he, marked_pair, marked_pair]
  refine add_le_add le_rfl ((restore g u v _ _).trans_eq ?_)
  rw [Sector.residual_comm, Sector.residual_one, monomial_mul, charge_unit, charge_unit,
    charge_double, sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

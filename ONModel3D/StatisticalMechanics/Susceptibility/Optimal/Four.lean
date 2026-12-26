module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Value
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! The cosine insertion has two orientations. Their contributions agree
after summation against the signed quadratic test. All radii are kept
explicitly even when labels coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (spread variance)
open PhaseDiagram.XY
open PhaseDiagram.XY.Current (cosineProduct fourier_product fourier_inv)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Graph I E) (q : I → ℝ)

theorem four_eq (a b x y : I) :
    Bond.four g q a x b y =
      (Real.sqrt (q x) * Real.sqrt (q y)) * (Real.sqrt (q a) * Real.sqrt (q b)) *
        fourier g.charge (g.weaken q) ((evaluation x / evaluation y) *
          (evaluation a / evaluation b)) := by
  simp only [Bond.four, Sector.residual_eq, Sector.ratePower_add,
    Current.ratePower_single, Function.comp_apply, Current.monomial_mul, Current.monomial_single,
    pow_one, div_mul_div_comm, mul_comm (evaluation x) (evaluation a),
    mul_comm (evaluation y) (evaluation b)]
  ring

theorem four_average (a b x y : I) :
    (Real.sqrt (q x) * Real.sqrt (q y)) * (Real.sqrt (q a) * Real.sqrt (q b)) *
        cosineProduct g.charge (g.weaken q) (evaluation x / evaluation y)
          (evaluation a / evaluation b) =
      (Bond.four g q a x b y + Bond.four g q a y b x) / 2 := by
  have he : evaluation x / evaluation y / (evaluation a / evaluation b) =
      ((evaluation y / evaluation x) * (evaluation a / evaluation b))⁻¹ := by
    rw [mul_inv, inv_div, div_eq_mul_inv (evaluation x / evaluation y)]
  rw [fourier_product, he, fourier_inv, four_eq, four_eq]
  ring

def variation (a b x y : I) : ℝ :=
  (Bond.four g q a x b y + Bond.four g q a y b x) / 2 - response g q a b * response g q x y

theorem change_eq (f : I → ℝ) (a b : I) :
    Bond.change g q f a b = ∑ x, ∑ y, f x * f y * variation g q a b x y := by
  have ht : ∑ x, ∑ y, f x * f y * Bond.four g q a y b x =
      ∑ x, ∑ y, f x * f y * Bond.four g q a x b y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have he (x y : I) : f x * f y * variation g q a b x y =
      (f x * f y * Bond.four g q a x b y + f x * f y * Bond.four g q a y b x) / 2 -
        response g q a b * (f x * (f y * response g q x y)) := by unfold variation; ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [ht, Bond.change, variance]
  simp only [spread, Finset.mul_sum]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Average

/-! Expand the second moment before applying the separated four-point
estimate. The first two sums run over D and the last two over E. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β]

def harmonicSum (D : Finset Site) (σ : SpinConfiguration 2) : ℂ :=
  ∑ x ∈ D, (XY.point (σ x) : ℂ)^2

theorem mul_conj_sum (D : Finset Site) (σ : SpinConfiguration 2) :
    harmonicSum D σ * conj (harmonicSum D σ) =
      ∑ x ∈ D, ∑ x' ∈ D, (((XY.point (σ x) / XY.point (σ x'))^2 : Circle) : ℂ) := by
  simp only [harmonicSum, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_pow, map_pow, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow]

private theorem norm_sq (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem harmonicSum_sq (D : Finset Site) (σ : SpinConfiguration 2) :
    ‖harmonicSum D σ‖ ^ 2 =
      ∑ x ∈ D, ∑ x' ∈ D, XY.re ((XY.point (σ x) / XY.point (σ x'))^2) := by
  simp only [norm_sq, mul_conj_sum, Complex.re_sum, XY.re]

theorem product_sq (D E : Finset Site) (σ : SpinConfiguration 2) :
    ‖harmonicSum D σ * harmonicSum E σ‖^2 =
      ∑ x ∈ D, ∑ x' ∈ D, ∑ y ∈ E, ∑ y' ∈ E,
        XY.re ((XY.point (σ x) * XY.point (σ y) /
          (XY.point (σ x') * XY.point (σ y')))^2) := by
  rw [norm_sq, map_mul, mul_mul_mul_comm, mul_conj_sum, mul_conj_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, ← Circle.coe_mul, ← mul_pow,
    div_mul_div_comm, XY.re]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem integral_two_sums (D : Finset Site)
    (F : Site → Site → SpinConfiguration 2 → ℝ) (hc : ∀ x y, Continuous (F x y)) :
    (∫ σ, ∑ x ∈ D, ∑ y ∈ D, F x y σ ∂ν.toMeasure) =
      ∑ x ∈ D, ∑ y ∈ D, ∫ σ, F x y σ ∂ν.toMeasure := by
  have hi (x y : Site) : Integrable (F x y) ν.toMeasure :=
    (hc x y).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ (fun y _ => hi x y)

theorem integral_harmonicSum_sq (hν : IsFreeBoundaryState β ν) (D : Finset Site) :
    (∫ σ, ‖harmonicSum D σ‖^2 ∂ν.toMeasure) = ∑ x ∈ D, ∑ x' ∈ D, kernel ν (x - x') := by
  simp only [harmonicSum_sq, integral_two_sums D _ continuous_dipole, integral_kernel hν]

theorem integral_product_sq (ν : ProbabilityMeasure (SpinConfiguration 2)) (D E : Finset Site) :
    (∫ σ, ‖harmonicSum D σ * harmonicSum E σ‖^2 ∂ν.toMeasure) =
      ∑ x ∈ D, ∑ x' ∈ D, ∑ y ∈ E, ∑ y' ∈ E,
        ∫ σ, XY.re ((XY.point (σ x) * XY.point (σ y) /
          (XY.point (σ x') * XY.point (σ y')))^2) ∂ν.toMeasure := by
  let H (x x' y y' : Site) (σ : SpinConfiguration 2) :=
    XY.re ((XY.point (σ x) * XY.point (σ y) / (XY.point (σ x') * XY.point (σ y')))^2)
  have hc (x : Site) : Continuous fun σ : SpinConfiguration 2 => XY.point (σ x) :=
    XY.point.continuous.comp (continuous_apply _)
  have hh (x x' y y' : Site) : Continuous (H x x' y y') :=
    XY.continuous_re.comp ((((hc x).mul (hc y)).div' ((hc x').mul (hc y'))).pow 2)
  simp only [product_sq]
  rw [integral_two_sums D (fun x x' σ => ∑ y ∈ E, ∑ y' ∈ E, H x x' y y' σ)
    (fun x x' => continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun y' _ => hh x x' y y')]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
    integral_two_sums E (H x x') (hh x x')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail
end

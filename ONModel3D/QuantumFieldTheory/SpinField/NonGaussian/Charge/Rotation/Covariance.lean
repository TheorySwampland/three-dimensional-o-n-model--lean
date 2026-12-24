module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Signal

/-! The two rotation identities (10). Averaging four rotations acting
by 1, −1, i, −i on the second harmonic removes all nonzero charges
appearing in either product, including when the sites coincide. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem continuous_square (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    Continuous (square ν R) :=
  (Complex.continuous_re.comp (continuous_window ν R)).pow 2

theorem square_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (σ : SpinConfiguration 2) :
    square ν R σ = (weight ν R)^2 * (Mesh.boxReading R σ)^2 := by
  rw [square, window, Complex.re_ofReal_mul, total_re, mul_pow]

theorem integral_square (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    (∫ σ, square ν R σ ∂ν.toMeasure) = 1 / 2 := by
  simp only [square_eq, integral_const_mul, weight_sq hν, variance_eq hν]
  change (2 * Mesh.boxVariance ν R)⁻¹ * Mesh.boxVariance ν R = _
  have hp := Mesh.boxVariance_pos hν R
  field_simp

theorem window_rotate (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (z : Circle) (σ : SpinConfiguration 2) :
    window ν R (rotate (XY.spinMul z) σ) = (z : ℂ) * window ν R σ := by
  have he (x : Site) :
      XY.point (rotate (XY.spinMul z) σ x) = z * XY.point (σ x) :=
    XY.point_rotate z (σ x)
  simp only [window, total, he, Circle.coe_mul, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

private def turn (u : Circle) : SpinConfiguration 2 → SpinConfiguration 2 :=
  rotate (XY.spinMul (XY.exists_square_root u).choose)

private def quarter : Circle :=
  ⟨Complex.I,by
    change Complex.I ∈ Metric.sphere (0 : ℂ) 1
    simp⟩

private theorem q_turn (u : Circle) (σ : SpinConfiguration 2) (x : Site) :
    q (turn u σ) x = ((u : ℂ) * (XY.point (σ x) : ℂ)^2).re := by
  let z := (XY.exists_square_root u).choose
  have hz : z * z = u := (XY.exists_square_root u).choose_spec
  change XY.re (XY.point (rotateSpin (XY.spinMul z) (σ x)) ^ 2) = _
  rw [XY.point_rotate, mul_pow, sq z, hz, XY.re, Circle.coe_mul, Circle.coe_pow]

private theorem square_split (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (σ : SpinConfiguration 2) :
    square ν R σ = (‖window ν R σ‖^2 + ((window ν R σ)^2).re) / 2 := by
  rw [square, Complex.sq_norm, Complex.normSq_apply, sq (window ν R σ), Complex.mul_re]
  ring

private theorem square_turn (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (u : Circle) (σ : SpinConfiguration 2) :
    square ν R (turn u σ) =
      (‖window ν R σ‖^2 + ((u : ℂ) * (window ν R σ)^2).re) / 2 := by
  let z := (XY.exists_square_root u).choose
  have hz : z * z = u := (XY.exists_square_root u).choose_spec
  rw [square_split, turn, window_rotate, norm_mul, Circle.norm_coe, one_mul, mul_pow,
    sq (z : ℂ), ← Circle.coe_mul, hz]

private theorem integral_orbit (hs : IsSpinSymmetric ν) {A B : SpinConfiguration 2 → ℝ}
    (hc : Continuous A)
    (he : ∀ σ, A σ + A (turn (-1) σ) + (A (turn quarter σ) + A (turn (-quarter) σ)) = B σ) :
    (∫ σ, A σ ∂ν.toMeasure) = (∫ σ, B σ ∂ν.toMeasure) / 4 := by
  have hi : Integrable A ν.toMeasure := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr (u) : Integrable (fun σ => A (turn u σ)) ν.toMeasure :=
    (hs (XY.spinMul (XY.exists_square_root u).choose)).integrable_comp_of_integrable hi
  have ht (u) : (∫ σ, A (turn u σ) ∂ν.toMeasure) = ∫ σ, A σ ∂ν.toMeasure :=
    hs.integral_rotate (XY.spinMul (XY.exists_square_root u).choose) hc
  simp only [← he]
  rw [integral_add (by exact hi.add (hr (-1))) (by exact (hr quarter).add (hr (-quarter))),
    integral_add hi (hr (-1)), integral_add (hr quarter) (hr (-quarter)), ht, ht, ht]
  ring

/-- First identity in (10), using the zero mean of the second harmonic. -/
theorem cov_square_q (hν : IsFreeBoundaryState β ν) (R : ℕ) (x : Site) :
    cov ν (square ν R) (fun σ => q σ x) = fusion ν R x / 4 := by
  have hq : (∫ σ, q σ x ∂ν.toMeasure) = 0 := integral_realHarmonic hν x
  rw [cov, hq, mul_zero, sub_zero, fusion]
  refine integral_orbit (Mesh.input_of_free hν).symmetric
    (A := fun σ => square ν R σ * q σ x)
    ((continuous_square ν R).mul (continuous_realHarmonic x)) ?_
  intro σ
  simp only [square_turn, q_turn, Circle.coe_neg]
  simp [square_split, q, XY.re, Circle.coe_pow, quarter, ← map_pow, Complex.mul_re]
  ring

/-- Second identity in (10). The product of the two harmonics retains
only its charge-zero part after multiplication by the magnetic square. -/
theorem cov_square_q_mul (hν : IsFreeBoundaryState β ν) (R : ℕ) (x y : Site) :
    cov ν (square ν R) (fun σ => q σ x * q σ y) =
      (mixed ν R x y - kernel ν (x-y)) / 4 := by
  have hq : (∫ σ, q σ x * q σ y ∂ν.toMeasure) = kernel ν (x-y) / 2 :=
    integral_realHarmonic_mul hν x y
  have hm : (∫ σ, square ν R σ * (q σ x * q σ y) ∂ν.toMeasure) = mixed ν R x y / 4 := by
    refine integral_orbit (Mesh.input_of_free hν).symmetric
      (A := fun σ => square ν R σ * (q σ x * q σ y))
      ((continuous_square ν R).mul
        ((continuous_realHarmonic x).mul (continuous_realHarmonic y))) ?_
    intro σ
    rw [div_pow, XY.real_div]
    simp only [square_turn, q_turn, Circle.coe_neg]
    simp [square_split, q, XY.re, XY.im, Circle.coe_pow, quarter, Complex.mul_re]
    ring
  rw [cov, hm, integral_square hν, hq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end

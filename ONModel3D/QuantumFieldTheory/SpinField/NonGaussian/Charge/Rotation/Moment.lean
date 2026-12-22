module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Box
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Ward

/-! Rotating a constant magnetic window. The Ward identity determines
the mixed fourth moment, so the normalized complex gap is exactly one
third of the real box deficit divided by the squared real variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Critical Mesh Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}

theorem total_eq (R : ℕ) (σ : SpinConfiguration 2) :
    total R σ = XY.complexCoord (weightedSpin (box R) (fun _ => 1) σ) := by
  simp only [weightedSpin, one_smul, map_sum]
  rfl

theorem total_re (R : ℕ) (σ : SpinConfiguration 2) :
    (total R σ).re = boxReading R σ := by
  rw [total_eq, boxReading_eq]
  let v := weightedSpin (box R) (fun _ => 1) σ
  have h := Complex.orthonormalBasisOneI_repr_apply (XY.complexCoord v)
  exact (congrFun ((congrArg (fun w : SpinSpace 2 => w.ofLp)
    (XY.complexCoord.symm_apply_apply v).symm).trans h) 0).symm

theorem continuous_total (R : ℕ) : Continuous (total R) := by
  simp only [show total R = fun σ => XY.complexCoord
    (weightedSpin (box R) (fun _ => 1) σ) from funext (total_eq R)]
  exact XY.complexCoord.continuous.comp (continuous_weightedSpin _ _)

theorem continuous_window (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    Continuous (window ν R) :=
  continuous_const.mul (continuous_total R)

theorem variance_eq_spinForm (ht : IsTranslationInvariant ν) (R : ℕ) :
    variance ν R = spinForm ν (box R) (fun _ => 1) := by
  simp only [variance, total_eq, XY.complexCoord.norm_map]
  exact integral_norm_sq_spin_sum ht _ _

theorem variance_eq_sum (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    variance ν R = ∑ o ∈ box R, ∑ x ∈ box R, spinTwoPoint ν (x-o) := by
  rw [variance_eq_spinForm (input_of_free hν).reflected.stationary]
  simp only [spinForm, one_mul]

theorem variance_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    variance ν R = 2 * boxVariance ν R := by
  have h := input_of_free hν
  rw [variance_eq_spinForm h.reflected.stationary]
  simp only [boxVariance, boxReading_eq, h.symmetric.integral_weightedSpin_sq
    h.reflected.stationary]
  norm_num
  ring

theorem variance_pos (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    0 < variance ν R := by
  rw [variance_eq hν]
  exact mul_pos (by norm_num) (boxVariance_pos hν R)

/-- The two pure fourth moments agree, and either is three times the
mixed moment. Both identities use only internal symmetry. -/
theorem integral_total_fourth (hs : IsSpinSymmetric ν) (R : ℕ) :
    (∫ σ, ‖total R σ‖ ^ 4 ∂ν.toMeasure) =
      8 / 3 * ∫ σ, (boxReading R σ)^4 ∂ν.toMeasure := by
  let X (i : Fin (2 : ℕ+)) (σ : SpinConfiguration 2) : ℝ :=
    weightedSpin (box R) (fun _ => 1) σ i
  have hc (i) : Continuous (X i) := continuous_weightedSpin_apply 2 _ _ i
  have hi (i) : Integrable (fun σ => (X i σ)^4) ν.toMeasure :=
    ((hc i).pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : Integrable (fun σ => (X 0 σ)^2 * (X 1 σ)^2) ν.toMeasure :=
    (((hc 0).pow 2).mul ((hc 1).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : ‖total R σ‖ ^ 4 =
      (X 0 σ)^4 + (X 1 σ)^4 + 2 * ((X 0 σ)^2 * (X 1 σ)^2) := by
    rw [total_eq, XY.complexCoord.norm_map, show 4 = 2 * 2 from rfl, pow_mul,
      EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin 2, ‖X i σ‖ ^ 2) ^ 2 = _
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change ((X 0 σ)^2 + (X 1 σ)^2)^2 = _
    ring
  have hs' : (∫ σ, (X 1 σ)^4 ∂ν.toMeasure) = ∫ σ, (X 0 σ)^4 ∂ν.toMeasure :=
    hs.swap_integral (box R) (fun _ => 1) 1 0 (continuous_id.pow 4)
  have hw : (∫ σ, (X 0 σ)^4 ∂ν.toMeasure) =
      3 * ∫ σ, (X 0 σ)^2 * (X 1 σ)^2 ∂ν.toMeasure := by
    have h := hs.ward_power (show (0 : Fin (2 : ℕ+)) ≠ 1 by decide)
      (box R) (fun _ => 1) 2
    norm_num at h
    exact h
  simp only [he, boxReading_eq]
  change _ = 8 / 3 * ∫ σ, (X 0 σ)^4 ∂ν.toMeasure
  rw [integral_add (by exact (hi 0).add (hi 1)) (hm.const_mul 2), integral_add (hi 0) (hi 1),
    integral_const_mul, hs', hw]
  ring

theorem weight_sq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    weight ν R ^ 2 = (variance ν R)⁻¹ := by
  rw [weight, inv_pow, Real.sq_sqrt (variance_pos hν R).le]

theorem integral_window_sq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∫ σ, ‖window ν R σ‖^2 ∂ν.toMeasure) = 1 := by
  simp only [window, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul, weight_sq hν]
  exact inv_mul_cancel₀ (variance_pos hν R).ne'

theorem integral_window_fourth (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∫ σ, ‖window ν R σ‖^4 ∂ν.toMeasure) =
      (∫ σ, ‖total R σ‖^4 ∂ν.toMeasure) / (variance ν R)^2 := by
  have he : ‖(weight ν R : ℂ)‖^4 = ((variance ν R)^2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, show 4 = 2 * 2 from rfl, pow_mul, sq_abs,
      weight_sq hν, inv_pow]
  simp only [window, norm_mul, mul_pow, he, integral_const_mul, div_eq_inv_mul]

theorem gap_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    gap ν R = (boxDeficit ν R / (boxVariance ν R)^2) / 3 := by
  rw [gap, integral_window_fourth hν, integral_total_fourth (input_of_free hν).symmetric,
    variance_eq hν, boxDeficit]
  have hp := boxVariance_pos hν R
  field_simp
  ring

theorem gap_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    0 ≤ gap ν R := by
  rw [gap_eq hν]
  exact div_nonneg (div_nonneg (boxDeficit_nonneg hν R) (sq_nonneg _)) (by norm_num)

theorem gap_tendsto (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) : Tendsto (gap ν) atTop (𝓝 0) := by
  have h := (boxRatio_tendsto hν hF hW).div_const 3
  rw [zero_div] at h
  exact h.congr' (Eventually.of_forall fun R => (gap_eq hν R).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end

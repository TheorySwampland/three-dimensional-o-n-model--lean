module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate the two boundary expenses with the same polynomial
variation. The cost of that variation is uniform in the angle, even
when the pole approaches an endpoint of the semicircle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real MeasureTheory Set Polynomial

variable {F P : ℝ → ℝ} {p q v k : ℝ[X]} {s c b M t ε L : ℝ}

private theorem integral_constant (B : ℝ) :
    (∫ _ in Ioo (0 : ℝ) 1, B) = B := by
  rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
  simp

private theorem integrable_constant (B : ℝ) :
    IntegrableOn (fun _ : ℝ => B) (Ioo 0 1) :=
  continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem folded_bound {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hi : IntegrableOn (folded f) (Ioo 0 1))
    (hl : ∀ u ∈ Icc (-1 : ℝ) 1, f u ≤ B * u ^ 2) :
    (∫ u in Ioo (0 : ℝ) 1, folded f u) ≤ B := by
  refine (integral_mono_ae hi (integrable_constant B) ?_).trans_eq (integral_constant B)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hp : u ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hu.1.le, hu.2.le⟩
  have hn : -u ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hp.2, neg_le.mpr hp.1⟩
  have hw : 0 ≤ baseWeight u := div_nonneg
    (sub_nonneg.mpr (pow_le_one₀ hu.1.le hu.2.le)) (by norm_num)
  have hu' := hu.1.ne'
  rw [folded]
  apply (mul_le_mul_of_nonneg_left (add_le_add (hl u hp) (hl (-u) hn))
    (div_nonneg hw (sq_nonneg _))).trans
  rw [neg_sq, ← add_mul, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hu')]
  unfold baseWeight
  nlinarith only [hB, mul_nonneg hB (sq_nonneg u)]

private theorem arc_bound (hP : Band P) (hv : Represents k v)
    (hi : IntegrableOn (upperExcess F P s c b p q v M t) (Ioo 0 1))
    (hL : Uniform v L) (hM : ∀ x, |P x| ≤ M)
    (hB : ∀ r ∈ Icc (0 : ℝ) 1, arcNorm F s c r * exp (2 * arcPart b p q r) ≤ exp (12 * ε)) :
    (∫ r in Ioo (0 : ℝ) 1, upperExcess F P s c b p q v M t r) ≤
      exp (12 * ε) * (1 + 2*t*(π / 4 * v.coeff 1 * P s - gain P s k c) + t^2*M^2*L) - 1 := by
  have h := (hP.cross_integrable hv s c).const_mul (2*t)
  let f := fun r => 1 + 2*t*cross P s c v r
  have hf : IntegrableOn f (Ioo 0 1) := (integrable_constant 1).add h
  have hg : IntegrableOn (fun r => f r + t^2*M^2*L) (Ioo 0 1) :=
    hf.add (integrable_constant _)
  have hj : IntegrableOn (fun r => exp (12*ε) * (f r + t^2*M^2*L) - 1) (Ioo 0 1) :=
    (hg.const_mul _).sub (integrable_constant 1)
  refine (integral_mono_ae hi hj ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr =>
    upper_estimate hL hM hB t (Ioo_subset_Icc_self hr))).trans_eq ?_
  rw [integral_sub (hg.const_mul _) (integrable_constant 1), integral_const_mul,
    integral_add hf (integrable_constant _), integral_constant, integral_constant]
  unfold f
  rw [integral_add (integrable_constant _) h, integral_constant, integral_const_mul,
    hP.cross_integral hv]

theorem expense_bound (h : Density F) (h₂ : ContDiff ℝ 2 F) (hP : Band P)
    (hv : Represents k v) (hL : Uniform v L) (hM : ∀ x, |P x| ≤ M)
    (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε)
    (hl : ∀ u ∈ Icc (-1 : ℝ) 1, diameterNorm F s c u * exp (2 * basePart b p u) ≤
      exp (6 * ε * u^2))
    (hu : ∀ r ∈ Icc (0 : ℝ) 1, arcNorm F s c r * exp (2 * arcPart b p q r) ≤ exp (12 * ε))
    (t : ℝ) : expense F P s c b p q v M t ≤
      exp (12 * ε) * (1 + 6 * ε + 2*t*(π / 4 * v.coeff 1 * P s - gain P s k c) +
        2 * t^2 * M^2 * L) - 1 := by
  have h₀ := hL.1
  have ha := folded_bound (B := exp (12 * ε) * (6 * ε + t^2 * M^2 * L)) (by positivity)
    (lowerExcess_integrable h h₂ hc hv.1 s b p M t)
    (fun _ hh => lower_estimate hL he hl M t hh)
  have hb := arc_bound hP hv (upperExcess_integrable h hP hv s c b p q M t) hL hM hu
  exact (add_le_add ha hb).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

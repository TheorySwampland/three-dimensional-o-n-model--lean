module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Variance
import Mathlib.Tactic

/-! A weighted Cauchy bound using second moments of resistances and fourth moments of block sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Weight

variable {T Ω : Type} [Fintype T] [MeasurableSpace Ω] {μ : Measure Ω}
  {D f X : Ω → T → ℝ} {G : Ω → ℝ} {C a J : ℝ}

def rate (T : Type) [Fintype T] (C J : ℝ) := C * √(Fintype.card T : ℝ) * √J

theorem rate_nonneg (T : Type) [Fintype T] (hC : 0 ≤ C) (J : ℝ) :
    0 ≤ rate T C J := by unfold rate; positivity

theorem young {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ha : 0 < a) (f x : ℝ) :
    2 * |f*x| ≤ t * ((d^2 + a^2*f^4) / (2*a)) + (x^2 / d) / t := by
  have h1 : 2 * |f*x| ≤ t * (d*f^2) + (x^2 / d) / t := by
    rw [abs_mul]
    field_simp
    have h := sq_nonneg (t*d*|f| - |x|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at h
    linarith only [h]
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ ht.le) le_rfl)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (d - a*f^2)]

theorem bound (hC : 0 ≤ C) (ha : 0 < a) (hJ : 0 ≤ J)
    (hd : ∀ σ i, 0 < D σ i)
    (hdi : ∀ i, Integrable (fun σ => D σ i ^ 2) μ)
    (hde : ∀ i, (∫ σ, D σ i ^ 2 ∂μ) ≤ C)
    (hfi : ∀ i, Integrable (fun σ => f σ i ^ 4) μ)
    (hfe : ∀ i, (∫ σ, f σ i ^ 4 ∂μ) ≤ C / a^2)
    (hG : Integrable G μ) (he : (∫ σ, G σ ∂μ) ≤ C * J)
    (hX : ∀ᵐ σ ∂μ, ∑ i, X σ i ^ 2 / D σ i ≤ G σ) :
    |∫ σ, ∑ i, f σ i * X σ i ∂μ| ≤ rate T C J / √a := by
  let A (i : T) (σ : Ω) := (D σ i ^ 2 + a^2 * f σ i ^ 4) / (2*a)
  have hi (i : T) (_ : i ∈ univ) : Integrable (A i) μ :=
    ((hdi i).add ((hfi i).const_mul _)).div_const _
  have hA (i : T) : (∫ σ, A i σ ∂μ) ≤ C / a := by
    unfold A
    rw [integral_div, integral_add (hdi i) ((hfi i).const_mul _), integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hfe i) (sq_nonneg a)
    rw [mul_div_cancel₀ _ (by positivity : a^2 ≠ 0)] at h1
    exact (div_le_div_of_nonneg_right (add_le_add (hde i) h1)
      (by positivity : 0 ≤ 2*a)).trans_eq (by ring)
  have hsum : (∫ σ, ∑ i, A i σ ∂μ) ≤ Fintype.card T * (C/a) := by
    rw [integral_finsetSum _ hi]
    exact (sum_le_sum fun i _ => hA i).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  rw [show rate T C J / √a = √(Fintype.card T * (C/a)) * √(C*J) by
    rw [rate, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div hC, Real.sqrt_mul hC]
    field_simp
    rw [← Real.sq_sqrt hC, Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring]
  apply FixedCenter.Large.Projection.le_sqrt_mul_sqrt (by positivity) (by positivity)
  intro t ht
  have hit := (integrable_finsetSum _ hi).const_mul t
  have hit' := hG.div_const t
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs zero_le_two).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg zero_le_two (abs_nonneg _))
    (hit.fun_add hit') ?_).trans ?_
  · filter_upwards [hX] with σ hσ
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun i _ => young (hd σ i) ht ha (f σ i) (X σ i)).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    conv_lhs => rhs; rw [← sum_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hσ ht.le)
  · rw [integral_add hit hit', integral_const_mul, integral_div]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum ht.le) (div_le_div_of_nonneg_right he ht.le)

end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end

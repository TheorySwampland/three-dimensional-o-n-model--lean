module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Plan

/-! A first absolute moment estimate is converted to an ordinary
square norm before averaging the rooted measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {μ : FieldLaw 2} {X Y : Field 2 → ℝ} {R C D : ℝ}

theorem center_sub (P Q : Space μ) : center P - center Q = center (P-Q) := by
  simp only [center,inner_sub_right,sub_smul]
  abel

private theorem split (x : ℝ) (hR : 0 < R) : x^2 ≤ R*|x| + R⁻¹^2*x^4 := by
  rcases le_total |x| R with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg x)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos hR)]
    have he := pow_le_pow_left₀ hR.le h 2
    rw [sq_abs] at he
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg x)).trans_eq (by ring)

theorem interpolate (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure)
    (hx : Fourth μ.toMeasure X C) (hy : Fourth μ.toMeasure Y D) (hR : 0 < R) :
    ‖center (lift μ X) - center (lift μ Y)‖^2 ≤
      R * (∫ ω, |X ω - Y ω| ∂μ.toMeasure) + R⁻¹^2 * (8*(C+D)) := by
  have hp : MemLp (fun ω => X ω - Y ω) 2 μ.toMeasure := hX.sub hY
  have he : lift μ X - lift μ Y = hp.toLp _ := by
    rw [lift_eq hX.coeFn_toLp,lift_eq hY.coeFn_toLp]
    apply Lp.ext
    filter_upwards [hX.coeFn_toLp,hY.coeFn_toLp,hp.coeFn_toLp,Lp.coeFn_sub
      (hX.toLp _) (hY.toLp _)] with ω hu hv ht hw
    rw [hw,Pi.sub_apply,hu,hv,ht]
  rw [center_sub,he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (center_norm _) 2).trans ?_
  rw [norm_sq_toLp]
  have hu := (hp.integrable (by norm_num)).abs.const_mul R
  have hv := (hx.sub hy).integrable.const_mul (R⁻¹^2)
  refine (integral_mono hp.integrable_sq (hu.add hv) (fun ω => split _ hR)).trans ?_
  rw [integral_add' hu hv,integral_const_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.sub hy).le (sq_nonneg _))

theorem abs_mean_le {x : Point 2} {r : ℝ} (h : Realizes μ x r C X) :
    (∫ ω, |X ω| ∂μ.toMeasure) ≤ 1 + C^2 := by
  have hp := h.memLp
  refine (integral_mono (hp.integrable (by norm_num)).abs
    ((integrable_const 1).add hp.integrable_sq) (fun ω => ?_)).trans ?_
  · change |X ω| ≤ 1 + (X ω)^2
    nlinarith only [sq_abs (X ω),sq_nonneg (|X ω|-1)]
  · rw [integral_add' (integrable_const 1) hp.integrable_sq,
      integral_const, probReal_univ, one_smul, ← norm_sq_toLp hp,← lift_eq hp.coeFn_toLp]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h.properties.2.2 _)

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.HeatIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini for the spatial heat representation of the signed Newton
pairing. Off the diagonal the time integral of the absolute value is
controlled by the integrable absolute Newton pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Set Real
open Critical (RealTest)

theorem ae_point_pair_ne : ∀ᵐ p : Point 2 × Point 2 ∂volume, p.1 ≠ p.2 := by
  change ∀ᵐ p ∂(volume : Measure (Point 2)).prod (volume : Measure (Point 2)), p.1 ≠ p.2
  refine (Measure.ae_prod_iff_ae_ae
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr ?_
  exact ae_of_all _ fun x => (volume.ae_ne x).mono fun _ h => Ne.symm h

private theorem pair_sq_pos {p : Point 2 × Point 2} (hp : p.1 ≠ p.2) :
    0 < ∑ i, (p.1 i - p.2 i)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

private theorem integral_heat_const {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ t in Ioi (0 : ℝ), c * ((√(π / t))^3 * exp (-a / (4*t)))) =
      (2 * π)^3 * (c / (4 * π * √a)) := by
  rw [integral_const_mul,integral_heat_newton ha]
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr ha).ne']
  norm_num

theorem integrable_heat_pair (f g : RealTest) :
    Integrable (fun z : (Point 2 × Point 2) × ℝ => f z.1.1 * g z.1.2 *
      ((√(π / z.2))^3 * exp (-(∑ i, (z.1.1 i - z.1.2 i)^2) / (4*z.2))))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).mpr ⟨?_,?_⟩
  · filter_upwards [ae_point_pair_ne] with p hp
    exact (integrable_heat_newton (pair_sq_pos hp)).const_mul (f p.1 * g p.2)
  · refine ((integrable_newton_pair f g).norm.const_mul ((2 * π)^3)).congr ?_
    filter_upwards [ae_point_pair_ne] with p hp
    have ha := pair_sq_pos hp
    have hn (t : ℝ) : ‖f p.1 * g p.2 *
        ((√(π / t))^3 * exp (-(∑ i, (p.1 i - p.2 i)^2) / (4*t)))‖ =
        ‖f p.1 * g p.2‖ * ((√(π / t))^3 * exp (-(∑ i, (p.1 i - p.2 i)^2) / (4*t))) := by
      rw [norm_mul,Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le)]
    simp only [hn]
    rw [norm_div,Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) Real.pi_pos.le) (Real.sqrt_nonneg _))]
    exact (integral_heat_const ha _).symm

theorem integral_heat_pair (f g : RealTest) :
    (∫ t in Ioi (0 : ℝ), ∫ p : Point 2 × Point 2, f p.1 * g p.2 *
      ((√(π / t))^3 * exp (-(∑ i, (p.1 i - p.2 i)^2) / (4*t)))) =
      (2 * π)^3 * ∫ p : Point 2 × Point 2, f p.1 * g p.2 /
        (4 * π * √(∑ i, (p.1 i - p.2 i)^2)) := by
  let H (p : Point 2 × Point 2) (t : ℝ) :=
    f p.1 * g p.2 * ((√(π / t))^3 * exp (-(∑ i, (p.1 i - p.2 i)^2) / (4*t)))
  have hi : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_heat_pair f g
  refine (integral_integral_swap hi).symm.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_point_pair_ne] with p hp
  exact integral_heat_const (pair_sq_pos hp) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end

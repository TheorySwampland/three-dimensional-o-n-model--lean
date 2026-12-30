module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Finite
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescale to the magnetic length. The second moment of the change
is enough because the logarithm can be expanded against the flat
pairing alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

def localKernel (L : ℝ) (K : Point 2 → ℝ) (x : Point 2) : ℝ :=
  K (L⁻¹ • x) / L ^ 6

def planePair (U L : ℝ) (F : Point 2 → ℝ) (x : Point 2) : ℝ :=
  L * quadratic x * vacuum U x - L ^ 3 * log (1 + quadratic x / L ^ 2) * F x

def flatPair (U : ℝ) (g : Point 2 → ℝ) (x : Point 2) : ℝ :=
  quadratic x * (vacuum U x - g x)

variable {L : ℝ}

private theorem quadratic_scale (hL : 0 < L) (x : Point 2) :
    quadratic (L⁻¹ • x) = quadratic x / L ^ 2 := by
  rw [quadratic, quadratic, Stress.Geometry.radius_smul (inv_nonneg.mpr hL.le)]
  field_simp

private theorem vacuum_scale (U : ℝ) (hL : 0 < L) (x : Point 2) :
    vacuum U (L⁻¹ • x) = L ^ 6 * vacuum U x := by
  rw [vacuum, vacuum, Stress.Geometry.radius_smul (inv_nonneg.mpr hL.le),
    mul_pow, inv_pow, div_mul_eq_div_div, div_inv_eq_mul, mul_comm (U ^ 2), mul_div_assoc]

theorem sourceIntegral_scale (U T : ℝ) (K : ℝ → Point 2 → ℝ) (hL : 0 < L) :
    sourceIntegral U K T = ∫ x, planePair U L (localKernel L (K T)) x := by
  have he (x : Point 2) : planePair U L (localKernel L (K T)) x =
      compensated U (K T) (L⁻¹ • x) / L ^ 3 := by
    rw [planePair, localKernel, compensated, quadratic_scale hL, vacuum_scale U hL]
    field_simp
  simp only [he, integral_div]
  rw [Measure.integral_comp_inv_smul_of_nonneg _ _ hL.le,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point],
    smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero 3 hL.ne')]
  rfl

theorem plane_error (U : ℝ) (hL : 0 < L) (F g : Point 2 → ℝ) (x : Point 2) :
    ‖planePair U L F x - L * flatPair U g x‖ ≤
      quadratic x ^ 2 * |g x| / L + quadratic x * (L * |F x - g x|) := by
  let a := quadratic x / L ^ 2
  have ha : 0 ≤ a := div_nonneg (quadratic_nonneg x) (sq_nonneg _)
  have he : planePair U L F x - L * flatPair U g x =
      L ^ 3 * logRemainder a * g x - L ^ 3 * log (1 + a) * (F x - g x) := by
    unfold planePair flatPair logRemainder a
    field_simp
    ring
  rw [he, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hL.le 3) (logRemainder_nonneg ha))]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logRemainder_quadratic ha) (by positivity : 0 ≤ L ^ 3))
      (abs_nonneg (g x))).trans_eq ?_
    unfold a
    field_simp
  · have hp : 0 ≤ log (1 + a) := log_nonneg (le_add_of_nonneg_right ha)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hL.le 3) hp)]
    have hl : log (1 + a) ≤ a := sub_nonneg.mp (logRemainder_nonneg ha)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L ^ 3)) (abs_nonneg _)).trans_eq ?_
    unfold a
    field_simp

theorem plane_difference (U : ℝ) (hL : 0 < L) {F g : Point 2 → ℝ}
    (hF : Measurable F) (hg : Integrable (flatPair U g))
    (hh : Integrable (fun x => quadratic x ^ 2 * |g x|)) {e η : ℝ} (hη : 0 < η)
    (h : ∀ x ≠ 0, L * |F x - g x| ≤ e * contactWeight η (radius x)) :
    |(∫ x, planePair U L F x) - L * ∫ x, flatPair U g x| ≤
      (∫ x, quadratic x ^ 2 * |g x|) / L + e * ∫ x, majorant η x := by
  have hi := (integrable_majorant hη).const_mul e
  have hb := (hh.div_const L).add hi
  have hm : Measurable (planePair U L F) := by
    have hq := quadratic_measurable
    have hv := vacuum_measurable U
    unfold planePair
    fun_prop
  have hc : ∀ᵐ x : Point 2, ‖planePair U L F x - L * flatPair U g x‖ ≤
      quadratic x ^ 2 * |g x| / L + e * majorant η x := by
    filter_upwards [Measure.ae_ne volume (0 : Point 2)] with x hx
    refine (plane_error U hL F g x).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (h x hx) (quadratic_nonneg x)).trans_eq (mul_left_comm _ _ _)
  have hgl := hg.const_mul L
  have hd : Integrable (fun x => planePair U L F x - L * flatPair U g x) :=
    hb.mono' (hm.aestronglyMeasurable.sub hgl.aestronglyMeasurable) hc
  have hp : Integrable (planePair U L F) := by
    simpa only [Pi.add_def, sub_add_cancel] using hd.add hgl
  rw [← integral_const_mul L, ← integral_sub hp hgl, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb hc).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hh.div_const L) hi, integral_div, integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A variance doubling controls exponential moments of a quadratic
function of either Gaussian coordinate, including variance zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window
open Four.Normal (gauss pdf integral_gauss integrable_gauss_iff integral_pdf integrable_pdf)

theorem comparison {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {D : ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x)
    (hg : Integrable g μ) (h : (∫ x, g x ∂μ) ≤ D) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ D := by
  have hi := hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]; exact hle x)
  exact ⟨hi, (integral_mono hi hg hle).trans h⟩

variable {v c : ℝ} {a : ℂ}

private theorem pdf_square (hv : 0 < v) (a z : ℂ) :
    pdf v a z * Real.exp (‖z-a‖^2/(4*v)) = 2 * pdf (2*v) a z := by
  have he : -‖z-a‖^2/(2*v) + ‖z-a‖^2/(4*v) = -‖z-a‖^2/(2*(2*v)) := by ring
  unfold Normal.pdf
  rw [mul_assoc, ← Real.exp_add, he]
  have := Real.pi_pos
  field_simp

private theorem square_centered (hv : 0 < v) (a : ℂ) :
    Integrable (fun z => Real.exp (‖z-a‖^2/(4*v))) (gauss v a) ∧
    (∫ z, Real.exp (‖z-a‖^2/(4*v)) ∂gauss v a) = 2 := by
  have hv' : 0 < 2*v := by positivity
  rw [integrable_gauss_iff hv, integral_gauss hv]
  simp only [smul_eq_mul, pdf_square hv]
  exact ⟨(integrable_pdf hv' a).const_mul _,
    by rw [integral_const_mul, integral_pdf hv', mul_one]⟩

private theorem square_le (hv : 0 < v) (hc : 0 ≤ c) (h : 8*c*v ≤ 1)
    (ha : ‖a‖ ≤ 1) (z : ℂ) :
    c * ‖z‖^2 ≤ 2*c + ‖z-a‖^2/(4*v) := by
  have hn : ‖z‖ ≤ ‖z-a‖ + 1 := by
    simpa only [sub_add_cancel] using (norm_add_le (z-a) a).trans (add_le_add_right ha _)
  have hs : ‖z‖^2 ≤ 2 + 2*‖z-a‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖z-a‖ - 1)]
  have hr : 2*c * ‖z-a‖^2 ≤ ‖z-a‖^2/(4*v) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖z-a‖)]
  linarith only [hr, mul_le_mul_of_nonneg_left hs hc]

def ceiling (c : ℝ) := 2 * Real.exp (2*c)

theorem square (hv : 0 ≤ v) (hc : 0 ≤ c) (h : 8*c*v ≤ 1) (ha : ‖a‖ ≤ 1) :
    Integrable (fun z => Real.exp (c*‖z‖^2)) (gauss v a) ∧
    (∫ z, Real.exp (c*‖z‖^2) ∂gauss v a) ≤ ceiling c := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [Normal.gauss_nonpos le_rfl, integral_dirac]
    refine ⟨integrable_dirac (by finiteness), ?_⟩
    have he : c*‖a‖^2 ≤ 2*c := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) hc,hc]
    exact (Real.exp_le_exp.mpr he).trans (by unfold ceiling; linarith only [Real.exp_pos (2*c)])
  obtain ⟨hi,he⟩ := square_centered hv a
  refine comparison (by fun_prop) (fun z => (Real.exp_pos _).le) ?_
    (hi.const_mul (Real.exp (2*c))) ?_
  · intro z
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (square_le hv hc h ha z)
  rw [integral_const_mul, he, ceiling, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end

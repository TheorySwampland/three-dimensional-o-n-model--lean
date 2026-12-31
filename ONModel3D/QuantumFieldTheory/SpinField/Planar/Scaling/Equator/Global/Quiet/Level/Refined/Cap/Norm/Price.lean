module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mass factors of the opposite dilations cancel. Thus the
entire power gain for the reflected covariance comes from the
two-point kernel at the separation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical Critical.Interaction Real Set MeasureTheory
open Cap.Scalar (Test)
open Cap.Cayley (Far radial resize_value)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ s R : ℝ} {a : Test Q c} (d : Scalar.Law Q c Δ)

def mass (a : Test Q c) := ∫ x, a.f x

theorem resize_mass (a : Test Q c) (hs : 0 < s) :
    mass (a.resize d.scales hs) = (s^Δ)⁻¹ * mass a := by
  rw [mass,mass,Stress.WardFlux.integral_scale_shift (a.resize d.scales hs).f 0 (inv_pos.mpr hs)]
  simp only [zero_add,resize_value d,smul_inv_smul₀ hs.ne',integral_const_mul]
  rw [rpow_sub hs,rpow_ofNat]
  field_simp

theorem compare (a b : Test Q c) (hΔ : 0 < Δ) (hR : 0 < R)
    (h : ∀ x, a.f x ≠ 0 → ∀ y, b.f y ≠ 0 → R ≤ radius (x-y)) :
    ⟪reading d.unit a.f,reading d.unit b.f⟫_ℝ ≤ R^(-2*Δ)*(mass a * mass b) := by
  have hi := d.unit 0 0 a.f b.f
  simp only [ite_true] at hi
  have hj := ((a.f.integrable (μ := volume)).mul_prod (b.f.integrable (μ := volume))).const_mul
    (R^(-2*Δ))
  have he : (∫ x : Point 2 × Point 2, R^(-2*Δ) * (a.f x.1 * b.f x.2)) =
      R^(-2*Δ)*(mass a*mass b) := by
    rw [mass,mass,integral_const_mul,Measure.volume_eq_prod,integral_prod_mul a.f b.f]
  rw [Prism.inner_reading,← he]
  refine integral_mono hi.1 hj ?_
  intro z
  change radius (z.1-z.2)^(-2*Δ)*a.f z.1*b.f z.2 ≤ R^(-2*Δ)*(a.f z.1*b.f z.2)
  by_cases h₁ : a.f z.1 = 0
  · rw [h₁,mul_zero,zero_mul,mul_zero]
  by_cases h₂ : b.f z.2 = 0
  · rw [h₂,mul_zero,mul_zero,mul_zero]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hR (h _ h₁ _ h₂)
    (by linarith only [hΔ])) (mul_nonneg (a.positive _) (b.positive _))

theorem price (h : Far a) (hΔ : 0 < Δ) (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    ⟪reading d.unit ((radial d a).resize d.scales (inv_pos.mpr hs.1)).f,
      reading d.unit (a.resize d.scales hs.1).f⟫_ℝ ≤
      ((1/2:ℝ)^(-2*Δ)*(mass (radial d a)*mass a))*s^(2*Δ) := by
  have hp := hs.1
  refine (compare d _ _ hΔ (show 0 < (1/2:ℝ)/s by positivity)
    (fun _ hx _ hy => separated d h hs hx hy)).trans_eq ?_
  rw [resize_mass d,resize_mass d,inv_rpow hp.le,inv_inv,div_rpow (by norm_num) hp.le,
    neg_mul,rpow_neg hp.le]
  have hn := (rpow_pos_of_pos hp Δ).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

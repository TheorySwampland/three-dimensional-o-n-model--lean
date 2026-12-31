module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Foot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Profile
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transport a side test from the unit circle to a physical
chord. A chord at constant longitude projection is perpendicular to
the middle meridian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open scoped ComplexConjugate

theorem arc_test {x p q c : ℂ} {ρ : ℝ}
    (hp : dist p c = ρ) (hq : dist q c = ρ) (hr : 0 < ρ) :
    x ∈ side c p q ↔ ((foot c ρ x - p)*conj (q-p)).im < 0 := by
  have he (x y : ℂ) : foot c ρ x - foot c ρ y = ρ • (direction c x - direction c y) := by
    rw [foot,foot,smul_sub]
    abel
  have hm := he x p
  have hn := he q p
  rw [foot_eq hp hr] at hm
  rw [foot_eq hp hr,foot_eq hq hr] at hn
  rw [hm,hn,side,mem_ofPred_eq,Edge.arc,mem_ofPred_eq]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [← mul_lt_mul_iff_right₀ (pow_pos hr 2),mul_zero]
  ring_nf

theorem perpendicular (x y : ℂ) (b : ℝ) :
    (x * conj y).im = across x b * along y b - along x b * across y b := by
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im,along,along,across,across]
  linarith only [congrArg (fun t => (x.im*y.re - x.re*y.im)*t) (sin_sq_add_cos_sq b)]

theorem along_sub (x y : ℂ) (b : ℝ) : along (x-y) b = along x b - along y b := by
  simp only [along,Complex.sub_re,Complex.sub_im]
  ring

theorem across_sub (x y : ℂ) (b : ℝ) : across (x-y) b = across x b - across y b := by
  simp only [across,Complex.sub_re,Complex.sub_im]
  ring

theorem along_ray (a u b : ℝ) : along (a • unit u) b = a*cos (u-b) := by
  simp only [along,unit,Complex.smul_re,Complex.smul_im,smul_eq_mul,cos_sub]
  ring

theorem across_ray (a u b : ℝ) : across (a • unit u) b = a*sin (u-b) := by
  simp only [across,unit,Complex.smul_re,Complex.smul_im,smul_eq_mul,sin_sub]
  ring

theorem cross_side {p q c : ℂ} {ρ : ℝ} (hp : dist p c = ρ) (hq : dist q c = ρ)
    (hr : 0 < ρ) {b : ℝ} (he : along p b = along q b) (ht : across p b < across q b)
    (x : ℂ) :
    x ∈ side c p q ↔ along p b < along (foot c ρ x) b := by
  rw [arc_test hp hq hr,perpendicular _ _ b,along_sub q p,he,sub_self,mul_zero,
    zero_sub,neg_lt_zero,across_sub q p,along_sub,he,mul_pos_iff_of_pos_right (sub_pos.mpr ht),
    sub_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact conversion of planar disk power into spherical
height. The multiplier is positive and bounded independently of
the radius and longitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Metric Real Biarc
open Tip (altitude)
open Bow.Fan (Data score offset scale zoom)

variable {θ d r u : ℝ} {x : ℂ}

def multiplier (θ d r : ℝ) (x : ℂ) :=
  Level.orbit (θ,r)^2 * (cos r + cos d) /
    ((4 + ‖Level.orbit (θ,r) • x‖^2) * sin r)

theorem multiply (h : Data θ d r) (x : ℂ) :
    multiplier θ d r x ∈ Ioc (0:ℝ) 100 := by
  have ho := orbit_pos (z := (θ,r)) ⟨h.base,h.radius⟩
  have hs := Latitude.widths_sin h.radius
  have hd := h.valid
  have hh : 0 < 4 + ‖Level.orbit (θ,r) • x‖^2 := by positivity
  refine ⟨div_pos (mul_pos (pow_pos ho _) hd) (mul_pos hh hs),?_⟩
  rw [multiplier,div_le_iff₀ (mul_pos hh hs)]
  have hi := mul_le_mul (pow_le_pow_left₀ ho.le (zoom h.base h.radius).2 2)
    (add_le_add (cos_le_one r) (cos_le_one d)) hd.le (by norm_num)
  have hj := mul_le_mul (show 4 ≤ 4 + ‖Level.orbit (θ,r) • x‖^2 by
    linarith only [sq_nonneg ‖Level.orbit (θ,r) • x‖]) (Tip.radius_bounds h.radius).1
    (by norm_num) hh.le
  linarith only [hi,hj]

theorem product (h : Data θ d r) :
    Level.orbit (θ,r)*Fan.scale θ d r*(cos r+cos d) = 2 := by
  have hp := Latitude.sin_pos_belt h.base
  have hs := Latitude.sum_pos h.base h.radius
  have hu := h.valid
  change 2*sin θ/(cos r+cos θ)*Fan.scale θ d r*(cos r+cos d) = 2
  rw [Fan.scale]
  field_simp

theorem identity (h : Data θ d r) (x : ℂ) (u : ℝ) :
    Level.orbit (θ,r)^2*(cos r+cos d)*Fan.score θ d r x u =
      (4-‖Level.orbit (θ,r) • x‖^2)*cos d +
      4*sin d*(cos u*(Level.orbit (θ,r) • x).re + sin u*(Level.orbit (θ,r) • x).im)
      - cos r*(4+‖Level.orbit (θ,r) • x‖^2) := by
  let m := Level.orbit (θ,r)
  let a := Fan.scale θ d r
  have he : m*a*(cos r+cos d) = 2 := product h
  have h₁ : m^2*a^2*(cos r+cos d)^2 = 4 := by
    linarith only [congrArg (· ^ 2) he]
  have h₂ : m^2*a^2*(cos r+cos d)*(sin r^2 - sin d^2) = 4*(cos d-cos r) := by
    rw [show sin r^2-sin d^2 = (cos r+cos d)*(cos d-cos r) by
      linarith only [sin_sq_add_cos_sq r,sin_sq_add_cos_sq d]]
    linarith only [congrArg (fun x => x*(cos d-cos r)) h₁]
  have h₃ := congrArg (fun t => m*sin d*x.re*cos u*t) he
  have h₄ := congrArg (fun t => m*sin d*x.im*sin u*t) he
  dsimp only [m,a] at h₂ h₃ h₄
  simp only [Fan.score_eq,Fan.size,Fan.offset,Fan.along,norm_smul,
    Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨h.base,h.radius⟩).le,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  linarith only [h₂,h₃,h₄]

theorem height_eq (d u : ℝ) (x : ℂ) : altitude d u (stereo x) = Latitude.height d u x := by
  rw [altitude,Tip.east,stereo_zero,stereo_one,stereo_two,Latitude.height]
  ring

theorem altitude_eq (h : Data θ d r) (x : ℂ) (u : ℝ) :
    (altitude d u (scaled θ r x)-cos r)/sin r = multiplier θ d r x * Fan.score θ d r x u := by
  have hs := Latitude.widths_sin h.radius
  rw [scaled,height_eq,multiplier,div_mul_eq_mul_div,identity h,Latitude.height]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end

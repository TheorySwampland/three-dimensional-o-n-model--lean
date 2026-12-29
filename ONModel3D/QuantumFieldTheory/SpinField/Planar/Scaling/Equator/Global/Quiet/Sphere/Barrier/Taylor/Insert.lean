module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Insert the two compact test expansions in the Taylor polynomial of
the tilted mean. The first and second coefficients depend only on the
cutoff radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical NonGaussian MeasureTheory Set
open Collision (Window)
open Probe (mean covariance cumulant rawMoment partition field)

variable {Q : FieldLaw 2} {q f g k : RealTest} {R A B C : ℝ}

variable {s Z : ℝ} {f₀ f₁ f₂ u u₁ u₂ : RealTest}

def slope (Q : FieldLaw 2) (q f₀ f₁ u₁ : RealTest) :=
  mean Q q f₁ - covariance Q q f₀ u₁

def quadratic (Q : FieldLaw 2) (q f₀ f₁ f₂ u₁ u₂ : RealTest) :=
  mean Q q f₂ - covariance Q q f₀ u₂ - covariance Q q f₁ u₁ +
    cumulant Q q f₀ u₁ u₁ / 2

private theorem Local.unit (hf : Local R B f) : Local R (B*1) f := by simpa

private theorem linear_error (h : Bounds Q q R B Z) (hm : FirstZero.RegularLaw Q)
    (hq : Window q) (hs : 0 < s) (hf : Expansion R B s f f₀ f₁ f₂) :
    |mean Q q f - (mean Q q f₀ + s * mean Q q f₁ + s^2 * mean Q q f₂)| ≤ Z*s^3 := by
  have he := h.one (pow_pos hs _) hf.error
  rw [← sub_sub,← sub_sub]
  simpa only [(mean_linear hm hq).map_sub,(mean_linear hm hq).map_smul,smul_eq_mul] using he

private theorem second_error (h : Bounds Q q R B Z) (hm : FirstZero.RegularLaw Q)
    (hq : Window q) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : Expansion R B s f f₀ f₁ f₂) (hu : Expansion R B s u 0 u₁ u₂) :
    |covariance Q q f u - (s * covariance Q q f₀ u₁ +
      s^2 * (covariance Q q f₀ u₂ + covariance Q q f₁ u₁))| ≤ 9*Z*s^3 := by
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hs' := hs.1
  have h₁ := hf.linear ht
  have h₂ := hu.constant ht
  have h₃ := hu.linear ht
  have h₄ := hu.error
  rw [show 2*B*s^2 = B*(2*s^2) by ring] at h₁ h₃
  rw [sub_zero,show 3*B*s = B*(3*s) by ring] at h₂
  rw [sub_zero] at h₃ h₄
  have ha := h.two (a := 2*s^2) (b := 3*s) (by positivity) (by positivity) h₁ h₂
  have hb := mul_le_mul_of_nonneg_left
    (h.two (b := 2*s^2) zero_lt_one (by positivity) hf.first.unit h₃) hs'.le
  have hc := h.two zero_lt_one (pow_pos hs' _) hf.base.unit h₄
  rw [← abs_of_pos hs',← abs_mul,abs_of_pos hs'] at hb
  simp only [(covariance_left hm hq u).map_sub,(covariance_left hm hq u).map_smul,
    (covariance_right hm hq f₀).map_sub,(covariance_right hm hq f₀).map_smul,
    (covariance_right hm hq f₁).map_sub,(covariance_right hm hq f₁).map_smul,
    smul_eq_mul] at ha hb hc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]

private theorem third_error (h : Bounds Q q R B Z) (hm : FirstZero.RegularLaw Q)
    (hq : Window q) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : Expansion R B s f f₀ f₁ f₂) (hu : Expansion R B s u 0 u₁ u₂) :
    |cumulant Q q f u u - s^2 * cumulant Q q f₀ u₁ u₁| ≤ 35*Z*s^3 := by
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hs' := hs.1
  have h₁ := hf.constant ht
  have h₂ := hu.constant ht
  have h₃ := hu.linear ht
  rw [show 3*B*s = B*(3*s) by ring] at h₁ h₂
  rw [show 2*B*s^2 = B*(2*s^2) by ring] at h₃
  rw [sub_zero] at h₂ h₃
  have hp : 0 < 3*s := by positivity
  have he : 0 < 2*s^2 := by positivity
  have ha := h.three hp hp hp h₁ h₂ h₂
  have hb := h.three zero_lt_one he hp hf.base.unit h₃ h₂
  have hc := mul_le_mul_of_nonneg_left
    (h.three zero_lt_one zero_lt_one he hf.base.unit hu.first.unit h₃) hs'.le
  rw [← abs_of_pos hs',← abs_mul,abs_of_pos hs'] at hc
  simp only [(cumulant_first hm hq u u).map_sub,(cumulant_second hm hq f₀ u).map_sub,
    (cumulant_second hm hq f₀ u).map_smul,(cumulant_third hm hq f₀ u₁).map_sub,
    (cumulant_third hm hq f₀ u₁).map_smul,smul_eq_mul] at ha hb hc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]

theorem Bounds.insert (h : Bounds Q q R B Z) (hm : FirstZero.RegularLaw Q)
    (hq : Window q) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : Expansion R B s f f₀ f₁ f₂) (hu : Expansion R B s u 0 u₁ u₂) :
    |mean Q q f - covariance Q q f u + cumulant Q q f u u / 2 -
      (mean Q q f₀ + slope Q q f₀ f₁ u₁ * s + quadratic Q q f₀ f₁ f₂ u₁ u₂ * s^2)| ≤
        28*Z*s^3 := by
  have h₁ := linear_error h hm hq hs.1 hf
  have h₂ := second_error h hm hq hs hf hu
  have h₃ := third_error h hm hq hs hf hu
  rw [abs_le,slope,quadratic]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end

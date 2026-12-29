module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The allowance independent of the aperture survives averaging
unchanged. Only the work term needs the power-law comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open MeasureTheory Set Real Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Loop Loop.Time
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}
    {p c x w a T B J : ℝ} {t : ℕ → ℝ} {i : ℕ} {H Z : ℝ → ℝ}

theorem dyadic_charge {A C P : ℝ} {f g h : ℝ → ℝ} (hw : 0 < w)
    (hf : IntervalIntegrable f volume w (2*w))
    (hg : IntervalIntegrable g volume w (2*w))
    (hh : IntervalIntegrable h volume w (2*w))
    (he : ∀ b ∈ Icc w (2*w), |A + f b - g b| ≤ C + P*h b) :
    |A + dyadic f w - dyadic g w| ≤ C + P*dyadic h w := by
  have hw' : w ≤ 2*w := by linarith only [hw]
  have hi := ((intervalIntegrable_const (c := A)).add hf).sub hg
  have hj := (intervalIntegrable_const (c := C)).add (hh.const_mul P)
  have hk := (intervalIntegral.abs_integral_le_integral_abs hw').trans
    (intervalIntegral.integral_mono_on hw' hi.abs hj he)
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hf) hg,
    intervalIntegral.integral_add intervalIntegrable_const hf,
    intervalIntegral.integral_add intervalIntegrable_const (hh.const_mul P),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    show 2*w-w = w by ring] at hk
  unfold dyadic
  rw [abs_le] at hk ⊢
  constructor <;> field_simp <;> linarith only [hk.1,hk.2]

theorem averaged (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T) (n : ℕ)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ v ∈ Ioc 0 (exp x),
      |freeSlope (entropy ν) v t-Z t| ≤ 8*H t*(v/exp x)^(-p))
    (hc : 0 < c) (hw : w ∈ Icc (c*exp x) (exp x/32)) (ha : a ∈ Icc (w/4) (w/2))
    (hB : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T+3 → |∫ y in u..v, Z (t i+y)| ≤ B)
    (hJ : (∫ y in 0..(T+3), H (t i+y)) ≤ J) :
    |middle (entropy ν) ρ T n t 0 i + Change.caps (entropy ν) ρ T n (t i) w a -
        Change.value (entropy ν) ρ T n (t i) w| ≤
      allowance p c T B J n + price p c *
        ((1/c/p)*(∫ y in 0..T, Fixed.motion (entropy ν) p x (t i+y))) := by
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  have hw' := (mul_pos hc (exp_pos _)).trans_le hw.1
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,by linarith only [hp.2]⟩
  have h₁ := readable (Plane.strip hν) hρ'
    (show 0 ≤ a by linarith only [ha.1,hw']) T (t i) n w (2*w)
  have h₂ := transfer_integrable hν hρ ⟨hw',by linarith only [hw.2,hx]⟩ T (t i) n
  have h₃ := Change.window hν hp hx hc hw (show (1:ℝ) ∈ Icc 1 2 by norm_num) hT (t i)
  simp only [one_mul] at h₃
  exact (dyadic_charge hw' h₁ h₂ h₃.1 (fun _ hb =>
    read hν hρ hT n hp' ⟨exp_pos _,hx⟩ hn hi hz hs hc hw ha hb hB hJ)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃.2 (price_nonneg hp' hc)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

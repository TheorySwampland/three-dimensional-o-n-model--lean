module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Average.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed opening the common slope may be set to zero. The
remaining outer-shoulder error fits in the same translated budget
window as the mixed endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x a b r X s t u T : ℝ}

def outerPrice (p x a : ℝ) := Relative.price p * (a/exp x)^(-p)

theorem outerPrice_nonneg (hp : p ∈ Ioc (0:ℝ) (1/384)) (ha : 0 < a) :
    0 ≤ outerPrice p x a :=
  mul_nonneg (Relative.price_pos ⟨hp.1,by linarith only [hp.2]⟩).le
    (rpow_nonneg (div_pos ha (exp_pos _)).le _)

theorem outer_bound (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (b/2)) (hb : 16*b ≤ exp x)
    (hr : 0 < r) (hX : r < X) :
    |outerError (entropy ν) r X b a| ≤ outerPrice p x a *
      (budget (entropy ν) p x (log r) + r/(X-r) *
        (∫ v in log r..log X, budget (entropy ν) p x v)) := by
  have hs (w : ℝ) (c : ℝ) (hc : c ∈ Ioc 0 (exp x)) :
      |freeSlope (entropy ν) c w - 0| ≤ 8*budget (entropy ν) p x w*(c/exp x)^(-p) := by
    rw [sub_zero,mul_right_comm]
    exact slope_bound hν hp.1 hx hc w
  have h := relative (Z := fun _ => 0) hν ⟨hp.1,by linarith only [hp.2]⟩
    ⟨exp_pos _,hx⟩ (fun w => zero_le_one.trans (budget_one hν hp.1 hx w))
    (budget_integrable hν hp.1 hx) (fun _ _ => intervalIntegrable_const) hs ha hb hX hr
  simpa only [outerError,outerPrice,mul_zero,sub_zero] using h

private theorem next_log (hκ : exp u ≤ 2*exp t) :
    log (exp u + 2*exp t) ≤ t+2 := by
  have he := log_le_log (add_pos (exp_pos u) (mul_pos two_pos (exp_pos t)))
    (show exp u + 2*exp t ≤ (2:ℝ)^2*exp t by linarith only [hκ])
  rw [log_mul (by norm_num) (exp_pos _).ne',log_pow,log_exp,Nat.cast_ofNat] at he
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem outer_window (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (exp x/64))
    (ht : s ≤ t) (hv : t+2 ≤ s+T) (hκ : exp u ≤ 2*exp t)
    (z : ℝ) (hz : z ∈ Icc (1/32:ℝ) (1/16)) :
    |outerError (entropy ν) (exp t) (exp u+2*exp t) (exp x*z) a| ≤
      outerPrice p x a * (budget (entropy ν) p x t +
        ∫ v in 0..T, budget (entropy ν) p x (s+v)) := by
  have h₁ : a ≤ exp x*z/2 := by
    linarith only [ha.2,mul_le_mul_of_nonneg_left hz.1 (exp_pos x).le]
  have h₂ : 16*(exp x*z) ≤ exp x := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 (exp_pos x).le]
  have h₃ : exp t < exp u+2*exp t := by linarith only [exp_pos t,exp_pos u]
  have hm := outer_bound hν hp hx ⟨ha.1,h₁⟩ h₂ (exp_pos t) h₃
  rw [log_exp] at hm
  have h₄ : t ≤ log (exp u+2*exp t) := (log_exp t).symm.trans_le
    (log_le_log (exp_pos t) h₃.le)
  have hj := Mixed.change hν hp.1 hx ht h₄ ((next_log hκ).trans hv)
  have hq : exp t/(exp u+2*exp t-exp t) ≤ 1 :=
    (div_le_one (sub_pos.mpr h₃)).mpr (by linarith only [exp_pos u])
  refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (outerPrice_nonneg hp ha.1))
  exact (mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg h₄ fun v _ => zero_le_one.trans (budget_one hν hp.1 hx v))
    hq).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join
end

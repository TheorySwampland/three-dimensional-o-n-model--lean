module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The mixed reading averaged in the relative opening has just the
initial budget and one time integral, both at the sampling cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

theorem width (r : ℝ) :
    (∫ _ in Icc (1/32:ℝ) (1/16), r) = (1/32:ℝ)*r := by
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num : (1/32:ℝ) ≤ 1/16),smul_eq_mul]
  norm_num

private theorem bound {C B J W : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hj : 0 ≤ J)
    (hw : W ≤ 3*(J/p)) :
    1/32*(3*C*B+3*C*J) + C*W ≤ 3*C*B + (3*C+3*C/p)*J := by
  rw [add_mul (3*C) (3*C/p),div_mul_eq_mul_div (3*C) p J,mul_div_assoc (3*C) J p]
  linarith only [mul_le_mul_of_nonneg_left hw hc,mul_nonneg hc hb,mul_nonneg hc hj]

theorem average (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    (∫ z in Icc (1/32:ℝ) (1/16), |Radial.endpoint (entropy ν) (exp x*z) t u -
      profile (entropy ν) p (t,x)|) ≤
      3*price p * budget (entropy ν) p x t +
        (3*price p+3*price p/p) * ∫ s in t..u, budget (entropy ν) p x s := by
  have hi := endpoint_integrable hν hp hx htu
  obtain ⟨hj,hb⟩ := toll_bound hν hp hx htu
  have hk : IntegrableOn (fun _ : ℝ => fee (entropy ν) p x t u) (Icc (1/32:ℝ) (1/16)) :=
    integrable_const _
  have he := setIntegral_mono_on hi (hk.add (hj.const_mul (price p))) measurableSet_Icc
    (fun _ hz => read_le hν hp hx htu hz)
  simp only [Pi.add_apply] at he
  rw [integral_add hk (hj.const_mul (price p)),width,integral_const_mul] at he
  exact he.trans (bound (price_pos hp.1).le (zero_le_one.trans (budget_one hν hp.1 hx t))
    (intervalIntegral.integral_nonneg htu fun s _ => zero_le_one.trans (budget_one hν hp.1 hx s))
    hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end

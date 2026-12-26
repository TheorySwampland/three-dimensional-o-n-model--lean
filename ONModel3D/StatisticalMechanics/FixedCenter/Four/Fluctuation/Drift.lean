module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Zero
import Mathlib.Tactic.Linarith

/-! For fixed radii the drift likelihood varies by at most the
factor exp(2 C |Zlast|). Here C can be any upper bound for the norm
of the complex drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ C : ℝ} {D : ℂ} {H : (Fin m → ℂ) → ℝ}

def upper (s : ℝ) (D : ℂ) (C : ℝ) (Z : ℂ) :=
  Real.exp (C * ‖Z‖ - (conj D).re - s*‖D‖^2/2)

theorem sandwich (s : ℝ) (hD : ‖D‖ ≤ C) (Z : ℂ) :
    Polar.tilt s D Z ≤ upper s D C Z ∧
      upper s D C Z ≤ Polar.tilt s D Z * Real.exp (2*C*‖Z‖) := by
  have h : |(Z * conj D).re| ≤ C * ‖Z‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj,mul_comm]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  rw [Polar.tilt,upper,sub_mul,one_mul,Complex.sub_re,← Real.exp_add,
    Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem last_congr {z z' : Fin m → ℂ} (he : radii z = radii z') :
    ‖Polar.last z‖ = ‖Polar.last z'‖ := by
  rw [← last_radii, he, last_radii]

theorem drift (hΔ : 0 < Δ) (hD : ‖D‖ ≤ C) (hH : Measurable H)
    (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1)
    {f : (Fin m → ℂ) → ℝ≥0∞} (hf : Measurable f) (hr : RadialTest f) :
    (∫⁻ z, f z * ENNReal.ofReal (H z) ∂Polar.law m Δ D) ≤
      ∫⁻ z, f z * ENNReal.ofReal
        (Real.exp (2*C*‖Polar.last z‖) * average Δ H (radii z)) ∂Polar.law m Δ D := by
  let s := (m:ℝ)*Δ
  let g (z : Fin m → ℂ) := ENNReal.ofReal (upper s D C (Polar.last z)) * f z
  have hu : Continuous (fun z : Fin m → ℂ => upper s D C (Polar.last z)) := by
    unfold upper
    exact (((continuous_const.mul Polar.continuous_last.norm).sub continuous_const).sub
      continuous_const).rexp
  have hg : Measurable g := hu.measurable.ennreal_ofReal.mul hf
  have he : RadialTest g := fun z z' h => by simp only [g, upper, last_congr h, hr z z' h]
  have hd : Measurable (fun z : Fin m → ℂ => ENNReal.ofReal (Polar.tilt (m*Δ) D (Polar.last z))) :=
    ((Polar.continuous_tilt s).comp
    (continuous_const (y := D) |>.prodMk (Polar.continuous_last (m := m)))).measurable.ennreal_ofReal
  have hm : Measurable (fun z => f z * ENNReal.ofReal
      (Real.exp (2*C*‖Polar.last z‖) * average Δ H (radii z))) :=
    hf.mul (((measurable_const.mul Polar.continuous_last.measurable.norm).exp.mul
      ((measurable_average Δ hH).comp continuous_radii.measurable)).ennreal_ofReal)
  rw [Polar.law_drift m hΔ D, lintegral_withDensity_eq_lintegral_mul _ hd
    (by exact hf.mul hH.ennreal_ofReal),lintegral_withDensity_eq_lintegral_mul _ hd hm]
  refine le_trans ?_ ((free hΔ hH hp hg he).le.trans ?_)
  · refine lintegral_mono fun z => ?_
    simp only [Pi.mul_apply, g, mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sandwich s hD _).1) _
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply, g,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hh := ENNReal.ofReal_le_ofReal (sandwich s hD (Polar.last z)).2
  rw [ENNReal.ofReal_mul (Polar.tilt_pos _ _ _).le] at hh
  refine le_trans (mul_le_mul_left (mul_le_mul_left hh _) _) ?_
  exact le_of_eq (by unfold s; ac_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end

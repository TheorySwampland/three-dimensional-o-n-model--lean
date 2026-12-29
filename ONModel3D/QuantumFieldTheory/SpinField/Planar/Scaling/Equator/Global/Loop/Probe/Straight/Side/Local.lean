module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
import Mathlib.Tactic.Positivity

/-! Local integrability of the isolated angular price at fixed mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

theorem debit_measurable (hs : StripEntropy S M) (β : ℝ) : Measurable (debit S β) := by
  unfold debit
  by_cases h : 2*β ∈ Ioc (0:ℝ) (1/1000000)
  · simp only [h, ite_true]
    let F (p : ℝ × ℝ) := WingMotion.arc S (exp p.1) β p.2 - Inner.fullCharge S (exp p.1) p.2
    have hf : Measurable F :=
      ((measurable_sin.comp measurable_snd).mul
        (((measurable_exp.comp measurable_fst).pow_const (2:ℕ)).mul
          (measurable_isolated hs (measurable_exp.comp measurable_fst) β measurable_snd))).sub
        (Inner.measurable_fullCharge_params hs (measurable_exp.comp measurable_fst) measurable_snd)
    exact hf.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc 0 (β/2))) |>.measurable
  simp only [h, ite_false]
  exact measurable_const

theorem debit_integrable (hs : StripEntropy S M) (β t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => debit S β (t+s)) (Potential.band k) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs.site 0 ∅)
  unfold Potential.band IntegrableOn
  refine Integrable.of_bound
    ((debit_measurable hs β).comp (measurable_const.add measurable_id)).aestronglyMeasurable
    ((exp (t+k))^2 * (4*M) * volume.real (Ioc 0 (β/2))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  rw [debit]
  split
  · rw [Shoulder.soloError]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun θ _ => ?_
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (le_trans (b := exp (t+s)^2*(M+M) + exp (t+s)^2*(2*M)) (add_le_add ?_
      (Inner.fullCharge_abs_le hs.site _ _)) ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (exp (t+s)))]
      refine (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (abs_sin_le_one θ)).trans ?_
      unfold Shoulder.isolated
      exact
        (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (rootMean_abs_le hs.site _) (TwoSided.pressure_bound hs.site _ _))) (sq_nonneg _))
    · rw [← mul_add, show M+M+2*M = 4*M by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
        (exp_le_exp.mpr (add_le_add_right hs'.2 _)) 2) (by positivity)
  rw [norm_zero]
  exact mul_nonneg (by positivity) measureReal_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end

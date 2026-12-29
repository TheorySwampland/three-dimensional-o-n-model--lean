module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Event bounds with an exponent below one give a moment of order
above one, by integration over the levels of the random variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {C D δ : ℝ}

def powerCost (C δ : ℝ) : ℝ := (1+δ) * (1 + C^(1/(1-δ)) / (1/(1-δ) - δ - 1))

theorem gap_pos (hδ : 0 < δ) (h : δ < 1) : 0 < 1/(1-δ) - δ - 1 := by
  have h₁ : 0 < 1-δ := by linarith
  have : 1/(1-δ) - δ - 1 = δ^2/(1-δ) := by field_simp; ring
  rw [this]
  positivity

theorem powerCost_nonneg (hC : 0 ≤ C) (hδ : 0 < δ) (h : δ < 1) : 0 ≤ powerCost C δ := by
  have := gap_pos hδ h
  unfold powerCost
  positivity

private theorem tail (hf : Integrable F μ) (hm : Measurable F) (hC : 0 ≤ C) (hδ' : δ < 1)
    (h : ∀ e, MeasurableSet e → (∫ ω in e, F ω ∂μ) ≤ C * μ.real e ^ δ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < F ω} ≤ (C/t)^(1/(1-δ)) := by
  let e := {ω | t < F ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const hm
  rcases (measureReal_nonneg (μ := μ) (s := e)).eq_or_lt with h₀|h₀
  · exact h₀.symm.trans_le (by positivity)
  have h₁ : t * μ.real e ≤ ∫ ω in e, F ω ∂μ := by
    have := setIntegral_mono_on (μ := μ) (s := e) (f := fun _ => t) (g := F)
      (integrable_const t).integrableOn hf.integrableOn he fun ω hω => (show t < F ω from hω).le
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at this
  have h₂ := h₁.trans (h e he)
  have h₃ : μ.real e ^ (1-δ) ≤ C/t := by
    rw [Real.rpow_sub h₀,Real.rpow_one,div_le_div_iff₀ (Real.rpow_pos_of_pos h₀ _) ht]
    linarith
  have h₄ : 0 < 1-δ := by linarith
  calc
    _ = (μ.real e ^ (1-δ))^(1/(1-δ)) := by
      rw [← Real.rpow_mul h₀.le,mul_one_div_cancel h₄.ne',Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h₃ (by positivity)

/-- Event bounds with an exponent below one give a moment above one. -/
theorem power_moment (hf : Integrable F μ) (hm : Measurable F) (h0 : ∀ ω, 0 ≤ F ω) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ' : δ < 1)
    (h : ∀ e, MeasurableSet e → (∫ ω in e, F ω ∂μ) ≤ C * μ.real e ^ δ) :
    Integrable (fun ω => F ω ^ (1+δ)) μ ∧ (∫ ω, F ω ^ (1+δ) ∂μ) ≤ powerCost C δ := by
  let q := 1/(1-δ)
  have hq : 0 < q - δ - 1 := gap_pos hδ hδ'
  have hl := lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all μ h0) hm.aemeasurable
    (show 0 < 1+δ by linarith)
  rw [show 1+δ-1 = δ by ring] at hl
  have h₁ : (∫⁻ t in Ioc (0:ℝ) 1, μ {ω | t < F ω} * ENNReal.ofReal (t^δ)) ≤ 1 := by
    refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ => 1) fun t ht => ?_).trans ?_
    · refine mul_le_one' prob_le_one ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one ht.1.le ht.2 hδ.le)
    simp
  have h₂ : (∫⁻ t in Ioi (1:ℝ), μ {ω | t < F ω} * ENNReal.ofReal (t^δ)) ≤
      ENNReal.ofReal (C^q / (q-δ-1)) := by
    have hi : IntegrableOn (fun t : ℝ => C^q * t^(δ-q)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    have he : (∫ t in Ioi (1:ℝ), C^q * t^(δ-q)) = C^q / (q-δ-1) := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) one_pos,Real.one_rpow,
        show δ-q+1 = -(q-δ-1) by ring,neg_div_neg_eq,mul_one_div]
    rw [← he,ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (Real.rpow_nonneg hC _)
        (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _))]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [← ofReal_measureReal,← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (tail hf hm hC hδ' h ht') (by positivity)).trans_eq ?_)
    rw [Real.div_rpow hC ht'.le,Real.rpow_sub ht']
    ring
  have h₃ : (∫⁻ ω, ENNReal.ofReal (F ω ^ (1+δ)) ∂μ) ≤ ENNReal.ofReal (powerCost C δ) := by
    rw [hl,← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,powerCost,
      ENNReal.ofReal_mul (by linarith)]
    refine mul_le_mul_right ((add_le_add h₁ h₂).trans_eq ?_) _
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity)]
  have hn : ∀ᵐ ω ∂μ, 0 ≤ F ω ^ (1+δ) := ae_of_all _ fun ω => Real.rpow_nonneg (h0 ω) _
  have hs : AEStronglyMeasurable (fun ω => F ω ^ (1+δ)) μ :=
    (hm.pow_const _).aestronglyMeasurable
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hs hn).mp
    (h₃.trans_lt ENNReal.ofReal_lt_top).ne,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hs]
  exact ENNReal.toReal_le_of_le_ofReal (powerCost_nonneg hC hδ hδ') h₃

/-- Both signs together. -/
theorem Tame.moment (hf : Tame μ F C δ) (hg : Tame μ (fun ω => -F ω) D δ) (hm : Measurable F)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 < δ) (hδ' : δ < 1) :
    Integrable (fun ω => |F ω| ^ (1+δ)) μ ∧ (∫ ω, |F ω| ^ (1+δ) ∂μ) ≤ powerCost (C+D) δ := by
  refine power_moment hf.finite.abs (continuous_abs.measurable.comp hm) (fun ω => abs_nonneg _) (by positivity) hδ hδ'
    fun e he => ?_
  have hi : Integrable (fun ω => max (F ω) 0) μ := hf.finite.sup (integrable_const (0:ℝ))
  have hj : Integrable (fun ω => max (-F ω) 0) μ := hg.finite.sup (integrable_const (0:ℝ))
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (hf.event e he) (hg.event e he))
  rw [← integral_add hi.restrict hj.restrict]
  exact integral_congr_ae (.of_forall fun ω => (max_zero_add_max_neg_zero_eq_abs_self (F ω)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end

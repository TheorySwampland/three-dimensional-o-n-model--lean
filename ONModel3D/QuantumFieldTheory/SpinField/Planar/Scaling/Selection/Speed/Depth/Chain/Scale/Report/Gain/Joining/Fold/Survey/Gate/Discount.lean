module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Together

/-! Use one common normalization for the geometry of the trial. The original probability measure still determines all posterior records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory Real
open Frontier (Bounded reading moment)
open Precision.Forest (value)
open Precision.Portion (UnitTest Moment Inward ratio excess)
open scoped Classical ENNReal

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} {d α β κ : ℝ}
    {X A H : I → Ω → ℝ} {level : I → ℕ}

def discount (μ : Measure Ω) (d : ℝ) := ENNReal.ofReal (exp (-d)) • μ

instance [IsFiniteMeasure μ] : IsFiniteMeasure (discount μ d) := by
  constructor
  rw [discount,_root_.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem discount_value (μ : Measure Ω) (d : ℝ) (Y : Ω → ℝ) :
    Precision.Forest.value (discount μ d) Y = exp (-d) * Precision.Forest.value μ Y := by
  rw [Precision.Forest.value,discount,integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
  rfl

theorem discounted : Moment (discount μ d) X α ↔
    ∀ s : Finset I, moment μ X s ≤ exp d * α^s.card := by
  apply forall_congr'
  intro s
  rw [discount_value,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm _ (exp d)]
  simp only [Precision.Forest.value,moment,reading,Finset.prod_apply]

theorem discount_one (hd : 0 ≤ d) (h : Moment μ X 1) : Moment (discount μ d) X 1 := by
  intro s
  rw [discount_value,one_pow]
  refine (mul_le_of_le_one_right (exp_pos _).le ?_).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  simpa only [one_pow] using h s

variable [IsProbabilityMeasure μ]

theorem discount_recover (hd : 0 ≤ d) (hx : ∀ i, UnitTest (X i))
    (hh : ∀ i, UnitTest (H i)) (hk : 0 < κ) (hl : ∀ i ω, κ ≤ H i ω) (ha : 0 < α)
    (hr : Inward μ (ratio X H) level) (hH : Moment (discount μ d) H (α^2)) :
    Moment (discount μ d) X α := by
  intro s
  have hu := UnitTest.prod hx s
  have hv := UnitTest.prod hh s
  have hn (ω) : 0 ≤ (∏ i ∈ s, ratio X H i) ω := by
    rw [Finset.prod_apply]
    exact prod_nonneg fun i _ => div_nonneg ((hx i).nonneg ω) ((hh i).nonneg ω)
  have hi : Integrable (∏ i ∈ s, ratio X H i) (discount μ d) :=
    (Precision.Portion.ratio_integrable (μ := μ) hx hh hk hl s).smul_measure ENNReal.ofReal_ne_top
  rw [← one_mul (α^s.card)]
  refine Precision.Portion.interpolate zero_lt_one (pow_pos ha _)
    hi hv.integrable hu.integrable hn hv.nonneg ?_ ?_ ?_
  · intro ω
    refine (hu.square ω).trans_eq ?_
    rw [Finset.prod_apply,Finset.prod_apply,Finset.prod_apply,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (div_mul_cancel₀ _ (hk.trans_le (hl i ω)).ne').symm
  · simpa only [one_pow] using discount_one hd hr.moment s
  · rw [← pow_mul,mul_comm,pow_mul]
    exact hH s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Average
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! The full prior-weighted observation law is a probability
measure. Both orders of integration are available for bounded
measurable readings. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)

def evidence (p : (I → Spin 2) × (K → ℝ)) :=
  (A.tilt g S p.1 p.2).mass 1

theorem evidence_continuous : Continuous (A.evidence g S) := by
  have h : Continuous (fun p : (I → Spin 2) × (K → ℝ) => (p.1, p.2, (1 : I → ℝ))) := by
    fun_prop
  have hc := (A.evidence_cont g S).comp h
  unfold evidence
  simpa only [Function.comp_def] using hc

theorem evidence_pos (p) : 0 < A.evidence g S p := (A.tilt g S p.1 p.2).mass_pos 1

theorem evidence_integrable : Integrable (A.evidence g S) ((LeeYang.prior I 2).prod volume) := by
  refine ⟨(A.evidence_continuous g S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => (A.evidence_pos g S p).le),
    lintegral_prod _ (A.evidence_continuous g S).measurable.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun ξ => A.output_mass g S ξ zero_le_one le_rfl) ?_
  rw [average_fixed]
  exact ENNReal.ofReal_lt_top

theorem evidence_integral :
    (∫ p, A.evidence g S p ∂(LeeYang.prior I 2).prod volume) = vacuum g 1 := by
  have hs (ξ) : (∫ y, A.evidence g S (ξ,y)) = fixedVacuum g S ξ 1 := by
    have hh := A.integral_reports g S ξ (fun _ => 1)
    simp only [integral_const,probReal_univ,one_smul,one_mul] at hh
    exact (div_eq_iff (fixed_pos g S ξ 1).ne').mp hh.symm |>.trans (one_mul _)
  have h := integral_pins g S (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,one_mul] at h
  rw [integral_prod _ (A.evidence_integrable g S)]
  simp_rw [hs]
  exact (div_eq_iff (vacuum_pos g 1).ne').mp h.symm |>.trans (one_mul _)

def joint : ProbabilityMeasure ((I → Spin 2) × (K → ℝ)) :=
  ⟨((LeeYang.prior I 2).prod volume).withDensity
      (fun p => ENNReal.ofReal (A.evidence g S p / vacuum g 1)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((A.evidence_integrable g S).div_const _)
        (ae_of_all _ fun p => div_nonneg (A.evidence_pos g S p).le (vacuum_pos g 1).le),
      integral_div, A.evidence_integral,div_self (vacuum_pos g 1).ne',ENNReal.ofReal_one]⟩

variable {F : ((I → Spin 2) × (K → ℝ)) → ℝ} {M : ℝ}

theorem integral_joint (F : ((I → Spin 2) × (K → ℝ)) → ℝ) :
    (∫ p, F p ∂(A.joint g S).toMeasure) =
      (∫ p, F p * A.evidence g S p ∂(LeeYang.prior I 2).prod volume) / vacuum g 1 := by
  change (∫ p, F p ∂((LeeYang.prior I 2).prod volume).withDensity
    (fun p => ENNReal.ofReal (A.evidence g S p / vacuum g 1))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    ((A.evidence_continuous g S).measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (A.evidence_pos g S p).le (vacuum_pos g 1).le),
    smul_eq_mul,mul_comm,mul_div_assoc]

theorem weighted_integrable (hf : Measurable F) (hb : ∀ p, |F p| ≤ M) :
    Integrable (fun p => F p * A.evidence g S p) ((LeeYang.prior I 2).prod volume) := by
  refine ((A.evidence_integrable g S).const_mul M).mono'
    (hf.mul (A.evidence_continuous g S).measurable).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (A.evidence_pos g S p)]
  exact mul_le_mul_of_nonneg_right (hb p) (A.evidence_pos g S p).le

theorem average_joint (hf : Measurable F) (hb : ∀ p, |F p| ≤ M) :
    (∫ p, F p ∂(A.joint g S).toMeasure) =
      ∫ ξ, ∫ y, F (ξ,y) ∂A.reports g S ξ ∂(pins g S).toMeasure := by
  rw [A.integral_joint,integral_prod _ (A.weighted_integrable g S hf hb),integral_pins]
  simp only [A.integral_reports,div_mul_cancel₀ _ (fixed_pos g S _ _).ne']
  rfl

theorem average_reverse (hf : Measurable F) (hb : ∀ p, |F p| ≤ M) :
    (∫ p, F p ∂(A.joint g S).toMeasure) =
      (∫ y, ∫ ξ, F (ξ,y) * A.evidence g S (ξ,y) ∂LeeYang.prior I 2) / vacuum g 1 := by
  rw [A.integral_joint,integral_prod_symm _ (A.weighted_integrable g S hf hb)]

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Likelihood of the old magnetic windows on a given wall

All Gaussian observations remain in the reference experiment. The
additional density of the sign answers is the conditional mean of
the product of their individual likelihoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

def evidence : ℝ := density ν X U J D A p / density ν X U J D ∅ p

theorem evidence_pos : 0 < evidence ν X U J D A p :=
  div_pos (density_pos ..) (density_pos ..)

@[simp] theorem evidence_empty : evidence ν X U J D ∅ p = 1 :=
  div_self (density_pos ..).ne'

theorem measurable_evidence : Measurable (evidence ν X U J D A) :=
  (measurable_density ..).div (measurable_density ..)

theorem continuous_evidence :
    Continuous fun σ : Channel.Field => evidence ν X U J D A ((σ,p.1.2),p.2) :=
  (continuous_density_at ν X U J D A p).div (continuous_density_at ν X U J D ∅ p)
    (fun _ => (density_pos ..).ne')

theorem continuous_factor :
    Continuous fun σ : Channel.Field => factor A ((σ,p.1.2),p.2) :=
  continuous_finsetProd A fun j _ => Relay.continuous_trial j.2.1 j.2.2 (p.2 j)

theorem posterior_tilt {f : Channel.Field → ℝ} (hf : Measurable f) :
    evidence ν X U J D A p * (∫ σ, f σ ∂(state ν X U J D A p).toMeasure) =
      ∫ σ, factor A ((σ,p.1.2),p.2) * f σ ∂(state ν X U J D ∅ p).toMeasure := by
  have hm : Measurable fun σ : Channel.Field => factor A ((σ,p.1.2),p.2) * f σ :=
    (continuous_factor A p).measurable.mul hf
  rw [evidence,state_average ν X U J D A p hf,state_average ν X U J D ∅ p hm,
    div_mul_eq_mul_div,mul_div_cancel₀ _ (density_pos ..).ne']
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [weight,factor,prod_empty,mul_one,mul_assoc]
  rfl

theorem evidence_eq :
    evidence ν X U J D A p =
      ∫ σ, factor A ((σ,p.1.2),p.2) ∂(state ν X U J D ∅ p).toMeasure := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    posterior_tilt ν X U J D A p (measurable_const (a := (1 : ℝ)))

theorem evidence_next (Q : Finset Site) (x : Pattern 2 Q) :
    evidence ν X U J D A p * nextDensity ν X U J D A p Q x =
      nextDensity ν X U J D ∅ p Q x * evidence ν X U (J ∪ Q) D A (fill Q (p,x)) := by
  unfold evidence nextDensity
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (density_pos ..).ne',
    div_mul_eq_mul_div,mul_div_cancel₀ _ (density_pos ..).ne']

theorem continuous_evidence_next (Q : Finset Site) :
    Continuous fun x => evidence ν X U (J ∪ Q) D A (fill Q (p,x)) :=
  (continuous_evidence ν X U (J ∪ Q) D A p).comp (continuous_fill Q p.1.1)

theorem evidence_average {Q : Finset Site} (hq : Q ⊆ U \ J) :
    (∫ x, evidence ν X U (J ∪ Q) D A (fill Q (p,x))
      ∂reading ν X U J D ∅ p Q) = evidence ν X U J D A p := by
  rw [integral_reading_density ν X D ∅ p hq]
  simp_rw [← evidence_next ν X U J D A p Q]
  rw [integral_const_mul,nextDensity_mass ν X U J D A p hq,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

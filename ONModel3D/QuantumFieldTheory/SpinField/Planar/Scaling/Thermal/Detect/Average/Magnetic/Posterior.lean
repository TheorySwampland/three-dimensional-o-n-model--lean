module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The posterior law and the clipped prediction of a fresh magnetic bit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag)

variable (β) in
def posterior (p : Sample) (η : Pattern 2 (U \ J)) : ℝ :=
  weight β ν X U D A (fill (U \ J) (p,η)) / density β ν X U J D A p

theorem posterior_pos (p : Sample) (η : Pattern 2 (U \ J)) :
    0 < posterior β ν X U J D A p η :=
  div_pos (weight_pos ..) (density_pos ..)

theorem measurable_posterior : Measurable (Function.uncurry (posterior β ν X U J D A)) :=
  ((measurable_weight ..).comp (measurable_fill _)).div
    ((measurable_density ..).comp measurable_fst)

theorem continuous_weight_at (p : Sample) :
    Continuous fun σ : Channel.Field => weight β ν X U D A ((σ,p.1.2),p.2) := by
  refine ((White.continuous_weight ν X U D).comp
    (continuous_id.prodMk (continuous_const (y := p.1.2)))).mul ?_
  exact continuous_finsetProd A fun j _ => Relay.continuous_trial j.2.1 j.2.2 (p.2 j)

theorem continuous_posterior (p : Sample) : Continuous (posterior β ν X U J D A p) :=
  ((continuous_weight_at ν X U D A p).comp (continuous_fill (U \ J) p.1.1)).div_const _

theorem posterior_integrable (p : Sample) :
    Integrable (posterior β ν X U J D A p) (reference 2 (U \ J)) :=
  (fiber_integrable ν X U (U \ J) D A p).div_const _

theorem posterior_mass (p : Sample) :
    (∫ η, posterior β ν X U J D A p η ∂reference 2 (U \ J)) = 1 := by
  unfold posterior
  rw [integral_div]
  exact div_self (density_pos ..).ne'

variable (β) in
def hidden (p : Sample) : ProbabilityMeasure (Pattern 2 (U \ J)) :=
  ⟨(reference 2 (U \ J)).withDensity fun η => ENNReal.ofReal (posterior β ν X U J D A p η),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (posterior_integrable ν X U J D A p)
          (ae_of_all _ fun η => (posterior_pos ..).le),posterior_mass,ENNReal.ofReal_one]⟩⟩

variable (β) in
def state (p : Sample) : Channel.State :=
  (hidden β ν X U J D A p).map (fillRegion (U \ J) p.1.1)

theorem integral_hidden (p : Sample) (f : Pattern 2 (U \ J) → ℝ) :
    (∫ η, f η ∂(hidden β ν X U J D A p).toMeasure) =
      ∫ η, posterior β ν X U J D A p η * f η ∂reference 2 (U \ J) := by
  have h : Measurable (posterior β ν X U J D A p) :=
    (continuous_posterior ν X U J D A p).measurable
  change (∫ η, f η ∂(reference 2 (U \ J)).withDensity
    (fun η => ENNReal.ofReal (posterior β ν X U J D A p η))) = _
  rw [integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun η => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (posterior_pos ..).le])

theorem integral_state (p : Sample) {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂(state β ν X U J D A p).toMeasure) =
      ∫ η, posterior β ν X U J D A p η * f (fillRegion (U \ J) p.1.1 η)
        ∂reference 2 (U \ J) := by
  rw [state,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_hidden]

theorem state_average (p : Sample) {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂(state β ν X U J D A p).toMeasure) =
      (∫ η, weight β ν X U D A (fill (U \ J) (p,η)) * f (fillRegion (U \ J) p.1.1 η)
        ∂reference 2 (U \ J)) / density β ν X U J D A p := by
  rw [integral_state ν X U J D A p hf]
  simp only [posterior,div_mul_eq_mul_div,integral_div]

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

variable (β) in
def evidence : ℝ := density β ν X U J D A p / density β ν X U J D ∅ p

theorem evidence_pos : 0 < evidence β ν X U J D A p :=
  div_pos (density_pos ..) (density_pos ..)

theorem posterior_tilt {f : Channel.Field → ℝ} (hf : Measurable f) :
    evidence β ν X U J D A p * (∫ σ, f σ ∂(state β ν X U J D A p).toMeasure) =
      ∫ σ, factor A ((σ,p.1.2),p.2) * f σ ∂(state β ν X U J D ∅ p).toMeasure := by
  have hm : Measurable fun σ : Channel.Field => factor A ((σ,p.1.2),p.2) * f σ :=
    (continuous_factor A p).measurable.mul hf
  rw [evidence,state_average ν X U J D A p hf,state_average ν X U J D ∅ p hm,
    div_mul_eq_mul_div,mul_div_cancel₀ _ (density_pos ..).ne']
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [weight,factor,prod_empty,mul_one,mul_assoc]
  rfl

theorem evidence_eq :
    evidence β ν X U J D A p =
      ∫ σ, factor A ((σ,p.1.2),p.2) ∂(state β ν X U J D ∅ p).toMeasure := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    posterior_tilt (β := β) ν X U J D A p (measurable_const (a := (1 : ℝ)))

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    {A : Finset Tag} {j : Tag}

variable (β) in
/-- Conditional mean of the two clipped coordinates. -/
def prediction (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2) :=
  ∫ σ, Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i ∂(state β ν X U J D A p).toMeasure

theorem prediction_bound (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2) :
    |prediction β ν X U J D A p j i| ≤ 1 / 4 := by
  rw [prediction,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one,one_mul] using
    norm_integral_le_of_norm_le_const
      (μ := (state β ν X U J D A p).toMeasure)
      (f := fun σ => Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i)
      (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le (Relay.abs_clipped _ _))

theorem predict_replace (hj : j ∉ A) (p : Sample) (y : Relay.Bit) :
    density β ν X U J D (insert j A) (replace j (p,y)) / density β ν X U J D A p =
      Relay.law (prediction β ν X U J D A p j) y := by
  refine Eq.trans ?_ (Relay.integral_trial (state β ν X U J D A p) j.2.1 j.2.2 y)
  rw [state_average ν X U J D A p (Relay.continuous_trial _ _ _).measurable]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  let t := fill (U \ J) (p,η)
  change White.weight β ν X U D t.1 * factor (insert j A) (replace j (t,y)) =
    White.weight β ν X U D t.1 * factor A t * Relay.trial j.2.1 j.2.2 t.1.1 y
  rw [factor_insert hj]
  simp only [channel,replace,Function.update_self]
  ac_rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end

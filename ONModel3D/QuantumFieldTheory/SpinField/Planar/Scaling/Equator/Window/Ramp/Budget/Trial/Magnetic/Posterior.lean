module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Weight

/-! # Posterior of the hidden spins in a mixed record

The reference on the unrevealed window is the product sphere law.
The observation and its true-angle history are fixed throughout the
normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag)

def posterior (p : Sample) (η : Pattern 2 (U \ J)) : ℝ :=
  weight ν X U D A (fill (U \ J) (p,η)) / density ν X U J D A p

theorem posterior_pos (p : Sample) (η : Pattern 2 (U \ J)) :
    0 < posterior ν X U J D A p η :=
  div_pos (weight_pos ..) (density_pos ..)

theorem measurable_posterior : Measurable (Function.uncurry (posterior ν X U J D A)) :=
  ((measurable_weight ..).comp (measurable_fill _)).div
    ((measurable_density ..).comp measurable_fst)

theorem continuous_weight_at (p : Sample) :
    Continuous fun σ : Channel.Field => weight ν X U D A ((σ,p.1.2),p.2) := by
  refine ((White.continuous_weight ν X U D).comp
    (continuous_id.prodMk (continuous_const (y := p.1.2)))).mul ?_
  exact continuous_finsetProd A fun j _ => Relay.continuous_trial j.2.1 j.2.2 (p.2 j)

theorem continuous_posterior (p : Sample) : Continuous (posterior ν X U J D A p) :=
  ((continuous_weight_at ν X U D A p).comp (continuous_fill (U \ J) p.1.1)).div_const _

theorem posterior_integrable (p : Sample) :
    Integrable (posterior ν X U J D A p) (reference 2 (U \ J)) :=
  (fiber_integrable ν X U (U \ J) D A p).div_const _

theorem posterior_mass (p : Sample) :
    (∫ η, posterior ν X U J D A p η ∂reference 2 (U \ J)) = 1 := by
  unfold posterior
  rw [integral_div]
  exact div_self (density_pos ..).ne'

def hidden (p : Sample) : ProbabilityMeasure (Pattern 2 (U \ J)) :=
  ⟨(reference 2 (U \ J)).withDensity fun η => ENNReal.ofReal (posterior ν X U J D A p η),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (posterior_integrable ν X U J D A p)
          (ae_of_all _ fun η => (posterior_pos ..).le),posterior_mass,ENNReal.ofReal_one]⟩⟩

def state (p : Sample) : Channel.State :=
  (hidden ν X U J D A p).map (fillRegion (U \ J) p.1.1)

theorem integral_hidden (p : Sample) (f : Pattern 2 (U \ J) → ℝ) :
    (∫ η, f η ∂(hidden ν X U J D A p).toMeasure) =
      ∫ η, posterior ν X U J D A p η * f η ∂reference 2 (U \ J) := by
  have h : Measurable (posterior ν X U J D A p) :=
    (continuous_posterior ν X U J D A p).measurable
  change (∫ η, f η ∂(reference 2 (U \ J)).withDensity
    (fun η => ENNReal.ofReal (posterior ν X U J D A p η))) = _
  rw [integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun η => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (posterior_pos ..).le])

theorem integral_state (p : Sample) {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂(state ν X U J D A p).toMeasure) =
      ∫ η, posterior ν X U J D A p η * f (fillRegion (U \ J) p.1.1 η)
        ∂reference 2 (U \ J) := by
  rw [state,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_hidden]

theorem state_average (p : Sample) {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂(state ν X U J D A p).toMeasure) =
      (∫ η, weight ν X U D A (fill (U \ J) (p,η)) * f (fillRegion (U \ J) p.1.1 η)
        ∂reference 2 (U \ J)) / density ν X U J D A p := by
  rw [integral_state ν X U J D A p hf]
  simp only [posterior,div_mul_eq_mul_div,integral_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

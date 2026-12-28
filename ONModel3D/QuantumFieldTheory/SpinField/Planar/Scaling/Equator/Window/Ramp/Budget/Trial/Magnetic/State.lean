module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Posterior

/-! # Measurability of the conditional spin law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag)

theorem lintegral_state (p : Sample) {f : Channel.Field → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f σ ∂(state ν X U J D A p).toMeasure) =
      ∫⁻ η, ENNReal.ofReal (posterior ν X U J D A p η) * f (fillRegion (U \ J) p.1.1 η)
        ∂reference 2 (U \ J) := by
  have h : Measurable (posterior ν X U J D A p) :=
    (continuous_posterior ν X U J D A p).measurable
  rw [state,ProbabilityMeasure.toMeasure_map,lintegral_map hf (continuous_fill _ _).measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ h.ennreal_ofReal
    (hf.comp (continuous_fill _ _).measurable)

theorem state_measurable : Measurable fun p => (state ν X U J D A p).toMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let f := s.indicator (1 : Channel.Field → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have hm : Measurable fun p : Sample × Pattern 2 (U \ J) =>
      ENNReal.ofReal (posterior ν X U J D A p.1 p.2) *
        f (fillRegion (U \ J) p.1.1.1 p.2) :=
    (measurable_posterior ν X U J D A).ennreal_ofReal.mul
      (hf.comp (measurable_fill (U \ J)).fst.fst)
  have he (p : Sample) :
      (state ν X U J D A p).toMeasure s = ∫⁻ σ, f σ ∂(state ν X U J D A p).toMeasure :=
    (lintegral_indicator_one hs).symm
  simp only [he,lintegral_state ν X U J D A _ hf]
  exact hm.lintegral_prod_right'

def stateKernel : Kernel Sample Channel.Field :=
  ⟨fun p => (state ν X U J D A p).toMeasure, state_measurable ..⟩

instance : IsMarkovKernel (stateKernel ν X U J D A) :=
  ⟨fun p => (state ν X U J D A p).property⟩

theorem replace_spins (p : Sample) (η : Pattern 2 (U \ J)) (i : Site) (hi : i ∈ J) :
    fillRegion (U \ J) p.1.1 η i = p.1.1 i := by
  simp [fillRegion,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

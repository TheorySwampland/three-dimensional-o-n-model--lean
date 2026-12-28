module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Factorization

/-! # Continuous posterior channels on the true-angle reference -/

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

theorem continuous_mass {f : Channel.Field → ℝ} (hf : Continuous f) :
    Continuous fun σ : Channel.Field => mass ν X U J D A ((σ,p.1.2),p.2) f := by
  let g (σ : Channel.Field) (η : Pattern 2 (U \ J)) :=
    let τ := fillRegion (U \ J) σ η
    weight ν X U D A ((τ,p.1.2),p.2) * f τ
  have hc : Continuous (Function.uncurry g) :=
    ((continuous_weight_at ν X U D A p).mul hf).comp (continuous_fillRegion (U \ J))
  have h : Continuous fun σ => ∫ η, g σ η ∂reference 2 (U \ J) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference 2 (U \ J)) hc isCompact_univ
  exact h

theorem continuous_state_mean {f : Channel.Field → ℝ} (hf : Continuous f) :
    Continuous fun σ : Channel.Field =>
      ∫ τ, f τ ∂(state ν X U J D A ((σ,p.1.2),p.2)).toMeasure := by
  have h : Continuous fun σ : Channel.Field => mass ν X U J D A ((σ,p.1.2),p.2) f /
      density ν X U J D A ((σ,p.1.2),p.2) :=
    (continuous_mass ν X U J D A p hf).div (continuous_density_at ν X U J D A p)
    (fun _ => (density_pos ..).ne')
  simp only [mass_average ν X U J D A _ hf.measurable,
    mul_div_cancel_left₀ _ (density_pos ..).ne'] at h
  exact h

theorem continuous_prediction (Z : Finset Site) (j : Tag) (i : Fin 2) :
    Continuous fun z : Pattern 2 Z => prediction ν X U (J ∪ Z) D A (fill Z (p,z)) j i :=
  (continuous_state_mean ν X U (J ∪ Z) D A p
    ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2))).comp
      (continuous_fill Z p.1.1)

theorem continuous_nextDensity (Z Q : Finset Site) :
    Continuous (Function.uncurry fun z : Pattern 2 Z =>
      nextDensity ν X U (J ∪ Z) D A (fill Z (p,z)) Q) := by
  have h₁ : Continuous fun t : Pattern 2 Z × Pattern 2 Q =>
      fillRegion Q (fillRegion Z p.1.1 t.1) t.2 :=
    (continuous_fillRegion Q).comp
      (((continuous_fill Z p.1.1).comp continuous_fst).prodMk continuous_snd)
  have h₂ := ((continuous_density_at ν X U (J ∪ Z) D A p).comp
    (continuous_fill Z p.1.1)).comp (continuous_fst (Y := Pattern 2 Q))
  exact ((continuous_density_at ν X U (J ∪ Z ∪ Q) D A p).comp h₁).div h₂
    (fun _ => (density_pos ..).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

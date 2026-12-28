module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Continuous

/-! Scalar predictions on the physical magnetic sample, as functions
of that sample and of an extra exact wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Ramp.Budget.Trial.Substitute (Frame Screen)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open Stress.Fixed.Construction.Posterior.Precision

def forecast (ν : Ramp.Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (f : Ramp.Channel.Field → ℝ) (p : Sample) :=
  ∫ σ, f σ ∂(Magnetic.state ν X U J D A p).toMeasure

variable (ν X U J D A) in
theorem measurable_forecast (hf : Measurable f) :
    Measurable (forecast ν X U J D A f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := Magnetic.stateKernel ν X U J D A)).measurable

variable (ν X U J D A) in
theorem integrable_forecast (hf : Continuous f) (k : ℕ) :
    Integrable (fun p => forecast ν X U J D A f p ^ k) (Magnetic.law ν X A) := by
  obtain ⟨B,hb⟩ := compact_bound hf
  refine Integrable.of_bound ((measurable_forecast ν X U J D A hf.measurable).pow_const
    k).aestronglyMeasurable (B^k) (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_mean _ hb) _

variable (ν X J) in
theorem forecast_on (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ U)
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    On J D A (forecast ν X U J D A f) :=
  Budget.Plan.Fisher.mean_on ν X J hd ha hf hl

variable (ν X U J D A) in
theorem forecast_continuous (hf : Continuous f) (p : Sample) (Z : Finset Site) :
    Continuous fun z : Pattern 2 Z => forecast ν X U J D A f (fill Z (p,z)) :=
  (Magnetic.continuous_state_mean ν X U J D A p hf).comp (continuous_fill Z p.1.1)

theorem forecast_split (h : Substitute.History ν U J Z D A) (hf : Continuous f)
    (X : ℝ) (p : Sample) :
    forecast ν X U J D A f p =
      ∫ z, (h.prior X p).d z * forecast ν X U (J ∪ Z) D A f (fill Z (p,z))
        ∂reference 2 Z :=
  Magnetic.integral_split ν X D A p h.next hf

theorem forecast_average (h : Substitute.History ν U J Z D A) (hf : Continuous f)
    (hl : DependsOn f (U : Set Site)) (X : ℝ) (k : ℕ) :
    let F := forecast ν X U (J ∪ Z) D A f
    let u := fun p => ∫ z, F (fill Z (p,z))^k * (h.prior X p).d z ∂reference 2 Z
    Integrable u (Magnetic.law ν X A) ∧
      (∫ p, u p ∂Magnetic.law ν X A) = ∫ p, F p ^ k ∂Magnetic.law ν X A := by
  intro F u
  refine h.average X ((measurable_forecast _ _ _ _ _ _ hf.measurable).pow_const k)
    ?_ (integrable_forecast _ _ _ _ _ _ hf k)
  intro p q h₁ h₂ h₃
  exact congrArg (·^k) (forecast_on ν X (J ∪ Z) h.white h.trial hf.measurable hl
    p q h₁ h₂ h₃)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
end

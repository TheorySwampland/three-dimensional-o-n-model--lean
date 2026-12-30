module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar predictions on the physical magnetic sample, as functions of
that sample and of an extra exact wall, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Relative

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open Stress.Fixed.Construction.Posterior.Precision

variable (β) in
def forecast (ν : Ramp.Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (f : Ramp.Channel.Field → ℝ) (p : Magnetic.Sample) :=
  ∫ σ, f σ ∂(Ramp.Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure

variable (ν X U J D A) in
theorem measurable_forecast (hf : Measurable f) :
    Measurable (forecast β ν X U J D A f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := Ramp.Budget.Trial.Magnetic.stateKernel β ν X U J D A)).measurable

variable (ν X U J D A) in
theorem integrable_forecast (hf : Continuous f) (k : ℕ) :
    Integrable (fun p => forecast β ν X U J D A f p ^ k) (Magnetic.law ν X A) := by
  obtain ⟨B,hb⟩ := compact_bound hf
  refine Integrable.of_bound ((measurable_forecast ν X U J D A hf.measurable).pow_const
    k).aestronglyMeasurable (B^k) (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_mean _ hb) _

variable (ν X J) in
theorem forecast_on (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ U)
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    Magnetic.On J D A (forecast β ν X U J D A f) :=
  Ramp.Budget.Plan.Fisher.mean_on ν X J hd ha hf hl

variable (ν X U J D A) in
theorem forecast_continuous (hf : Continuous f) (p : Magnetic.Sample) (Z : Finset Site) :
    Continuous fun z : Pattern 2 Z => forecast β ν X U J D A f (Magnetic.fill Z (p,z)) :=
  (Ramp.Budget.Trial.Magnetic.continuous_state_mean ν X U J D A p hf).comp (continuous_fill Z p.1.1)

theorem forecast_split (h : Ramp.Budget.Trial.Substitute.History β ν U J Z D A) (hf : Continuous f)
    (X : ℝ) (p : Magnetic.Sample) :
    forecast β ν X U J D A f p =
      ∫ z, (h.prior X p).d z * forecast β ν X U (J ∪ Z) D A f (Magnetic.fill Z (p,z))
        ∂reference 2 Z :=
  Ramp.Budget.Trial.Magnetic.integral_split ν X D A p h.next hf

theorem forecast_average (h : Ramp.Budget.Trial.Substitute.History β ν U J Z D A) (hf : Continuous f)
    (hl : DependsOn f (U : Set Site)) (X : ℝ) (k : ℕ) :
    let F := forecast β ν X U (J ∪ Z) D A f
    let u := fun p => ∫ z, F (Magnetic.fill Z (p,z))^k * (h.prior X p).d z ∂reference 2 Z
    Integrable u (Magnetic.law ν X A) ∧
      (∫ p, u p ∂Magnetic.law ν X A) = ∫ p, F p ^ k ∂Magnetic.law ν X A := by
  intro F u
  refine h.average X ((measurable_forecast _ _ _ _ _ _ hf.measurable).pow_const k)
    ?_ (integrable_forecast _ _ _ _ _ _ hf k)
  intro p q h₁ h₂ h₃
  exact congrArg (·^k) (forecast_on ν X (J ∪ Z) h.white h.trial hf.measurable hl
    p q h₁ h₂ h₃)

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open NonGaussian.Bridge.Prediction (coord coord_cont)

theorem correlation (X : ℝ) (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) (hb : ∀ ξ, |f ξ| ≤ 1)
    (k : ℕ) :
    let m := forecast β ν X U J D A f
    (∫ p, m p^(k+1) ∂Magnetic.law ν X A) =
      ∫ p, m p^k * f p.1.1 ∂Magnetic.law ν X A := by
  intro m
  let H : Magnetic.Sample → ℝ := fun p => m p^k * f p.1.1
  have hm : Measurable m := measurable_forecast _ _ _ _ _ _ hf.measurable
  have ho := forecast_on (β := β) ν X J hd ha hf.measurable hl
  have hH : Measurable H := (hm.pow_const k).mul (hf.measurable.comp measurable_fst.fst)
  have hu : Magnetic.On U D A H := by
    intro p q h₁ h₂ h₃
    exact congrArg₂ (· * ·) (congrArg (· ^ k) (ho _ _ (fun i hi => h₁ i (hj hi)) h₂ h₃)) (hl h₁)
  have hi : Integrable H (Magnetic.law ν X A) := by
    refine Integrable.of_bound hH.aestronglyMeasurable 1 (.of_forall fun p => ?_)
    unfold H
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    have hp : |m p| ≤ 1 :=
      Stress.Fixed.Construction.Posterior.Precision.abs_mean _ hb
    exact (mul_le_of_le_one_right (by positivity) (hb _)).trans
      (pow_le_one₀ (abs_nonneg _) hp)
  refine Eq.trans ?_ (Ramp.Shell.Fisher.sample_integral X hν hj hd ha hH hu hi).2
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h₁ : Measurable fun σ => m p^k * f σ := hf.measurable.const_mul _
  have h₂ : Measurable fun σ => H (Shell.Fisher.replaceState (p,σ)) :=
    hH.comp (Shell.Fisher.measurable_replaceState.comp measurable_prodMk_left)
  dsimp only
  rw [pow_succ]
  change m p^k * (∫ σ, f σ ∂(Ramp.Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure) = _
  rw [← integral_const_mul,Ramp.Budget.Trial.Magnetic.integral_state _ _ _ _ _ _ _ h₁,
    Ramp.Budget.Trial.Magnetic.integral_state _ _ _ _ _ _ _ h₂]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : m (Shell.Fisher.replaceState (p,fillRegion (U \ J) p.1.1 η)) = m p :=
    ho _ _ (Magnetic.replace_spins U J p η) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [H,he]
  rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded

/-! A bounded test of the exterior record and white readings
can be integrated against the actual finite-window forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Magnetic (Sample On)
open Equator.Window.Bridge.Relative (forecast measurable_forecast forecast_on)
open Equator.Window.Ramp.Shell.Fisher (replaceState measurable_replaceState sample_integral)
open Stress.Fixed.Construction.Posterior.Precision (abs_mean)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Q : Finset Site} {D : Finset White.Tag}
    {f g : Ramp.Channel.Field → ℝ} {m : Sample → ℝ}

local notation "μ" => Magnetic.law ν X ∅
local notation "readout" => forecast ν X U J D ∅

theorem bounded (ν : Ramp.Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (hf : Measurable f) (hb : ∀ ξ, |f ξ| ≤ 1) :
    Bounded (forecast ν X U J D ∅ f) :=
  ⟨measurable_forecast _ _ _ _ _ _ hf,1,fun _ => abs_mean _ hb⟩

theorem project (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U) (hf : Measurable f)
    (hl : DependsOn f (U : Set Site)) (hb : ∀ ξ, |f ξ| ≤ 1)
    (hm : Bounded m) (ho : On J D ∅ m) :
    (∫ p, m p * f p.1.1 ∂μ) = ∫ p, m p * readout f p ∂μ := by
  let H : Sample → ℝ := fun p => m p * f p.1.1
  have hH : Bounded H := hm.mul ⟨hf.comp measurable_fst.fst,1,fun _ => hb _⟩
  have hu : On U D ∅ H := by
    intro p q h₁ h₂ h₃
    exact congrArg₂ (· * ·) (ho p q (fun i hi => h₁ i (hj hi)) h₂ h₃) (hl h₁)
  refine (sample_integral X hν hj hd (by simp) hH.meas hu (hH.integrable _)).2.symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h₁ : Measurable fun σ => m p * f σ := hf.const_mul _
  have h₂ : Measurable fun σ => H (replaceState (p,σ)) :=
    hH.meas.comp (measurable_replaceState.comp measurable_prodMk_left)
  dsimp only
  unfold forecast
  rw [← integral_const_mul,Magnetic.integral_state _ _ _ _ _ _ _ h₂,
    Magnetic.integral_state _ _ _ _ _ _ _ h₁]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : m (replaceState (p,fillRegion (U \ J) p.1.1 η)) = m p :=
    ho _ _ (Magnetic.replace_spins U J p η) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [H,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end

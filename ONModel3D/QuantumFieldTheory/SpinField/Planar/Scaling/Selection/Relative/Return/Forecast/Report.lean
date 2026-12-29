module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Read

/-! A white observation has the same integral on the enlarged
sample. This lets us compare both versions of the joint prediction
by testing each against the other. -/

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

local notation "readout" => forecast ν X U J D ∅

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Bridge (Layout UsesPins)
open Equator.Window.Bridge.Channel (Data)

variable {Λ : Finset Site} {K : Type} [Fintype K] {A : Bridge.Channel ↥Λ K}
    (l : Layout A X D) (σ₀ : SpinConfiguration 2)

local notation "G" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ J
local notation "vol" => volumeLaw betaChi Λ 0 σ₀
local notation "π" => Magnetic.law vol X ∅
local notation "θ" => White.law vol X

theorem old_average (ν : Ramp.Channel.State) (X : ℝ)
    {u : White.Sample → ℝ} (hu : Measurable u) :
    (∫ p, u p.1 ∂Magnetic.law ν X ∅) = ∫ p, u p ∂White.law ν X :=
  (integral_map (μ := Magnetic.law ν X ∅) measurable_fst.aemeasurable
    hu.aestronglyMeasurable).symm.trans (by rw [(Magnetic.marginal ν X ∅).map_eq])

theorem test_sample (hJ : J ⊆ Λ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : DependsOn f (Λ : Set Site)) (hm : Bounded m) (ho : On J D ∅ m)
    (hc : ∀ p : Sample, Continuous fun σ => m ((σ,p.1.2),p.2)) :
    (∫ p, m p * f p.1.1 ∂π) = ∫ p, m p * side l J f p.1 ∂π := by
  let v := fun p : White.Sample => m (p,fun _ _ => false)
  have hv : Bounded v := hm.comp (measurable_id.prodMk measurable_const)
  have hJ' : White.On J D v := fun _ _ h₁ h₂ => ho _ _ h₁ h₂ (by simp)
  have he (p : Sample) : m p = v p.1 :=
    ho _ _ (fun _ _ => rfl) (fun _ _ => rfl) (by simp)
  have hr (y) : Continuous fun σ => v (σ,y) := hc ((XY.aligned,y),fun _ _ => false)
  simp_rw [he]
  exact (old_average vol X (u := fun p => v p * f p.1)
    (hv.meas.mul (hf.measurable.comp measurable_fst))).trans
    ((test_white l σ₀ hJ hf hb hl hJ' hv hr).trans
      (old_average vol X (u := fun p => v p * side l J f p)
        (hv.meas.mul (side_bounded l J hf hb).meas)).symm)

theorem both_sides (hf : Continuous f) (hg : Continuous g) :
    (∫ p, side l J f p.1 * side l J g p.1 ∂π) =
      ∫ p, A.value G T (localize Λ f) p * A.value G T (localize Λ g) p
        ∂(A.joint G T).toMeasure := by
  have hh := ((A.forecast_cont G T (localize_cont Λ hf)).measurable).mul
    (A.forecast_cont G T (localize_cont Λ hg)).measurable
  have hp : UsesPins T (fun p =>
    A.value G T (localize Λ f) p * A.value G T (localize Λ g) p) :=
    fun ξ η y => congrArg₂ (· * ·) (pins A J _ ξ η y) (pins A J _ ξ η y)
  exact (old_average vol X (u := fun p => side l J f p * side l J g p)
      (hh.comp l.project_meas)).trans (l.integral_project σ₀ betaChi_pos.le hh hp)

include l in
theorem direct (hJ : J ⊆ Λ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : DependsOn f (Λ : Set Site)) :
    (∫ p, f p.1.1 ∂π) =
      ∫ p, A.value G T (localize Λ f) p ∂(A.joint G T).toMeasure := by
  have hm := test_sample l σ₀ hJ hf hb hl (Bounded.const 1) (fun _ _ _ _ _ => rfl)
    (fun _ => continuous_const)
  simp only [one_mul] at hm
  rw [hm,old_average vol X (side_bounded l J hf hb).meas]
  exact l.integral_project σ₀ betaChi_pos.le
    (A.forecast_cont G T (localize_cont Λ hf)).measurable (pins A J _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end

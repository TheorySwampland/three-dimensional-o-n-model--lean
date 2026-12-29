module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Variance

/-! Read a continuous spin observable on the flattened Gaussian
channel, retaining all coordinates of the exact record. -/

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

def localize (Λ : Finset Site) (f : Ramp.Channel.Field → ℝ) :=
  f ∘ fillRegion Λ XY.aligned

theorem localize_cont (Λ : Finset Site) (hf : Continuous f) :
    Continuous (localize Λ f) :=
  hf.comp (continuous_fill _ _)

theorem localize_eq (hf : DependsOn f (Λ : Set Site)) (σ : Ramp.Channel.Field) :
    localize Λ f (fun x => σ x.val) = f σ := by
  exact hf fun i hi => by simp [fillRegion,show i ∈ Λ from hi]

def side (J : Finset Site) (f : Ramp.Channel.Field → ℝ) (p : White.Sample) :=
  A.value G (observedSites Λ J) (localize Λ f) (l.project p)

theorem pins (A : Bridge.Channel ↥Λ K) (J : Finset Site) (F : Pattern 2 Λ → ℝ) :
    UsesPins (observedSites Λ J) (A.value G (observedSites Λ J) F) :=
  fun ξ η y => (A.forecast_splice G (observedSites Λ J) ξ y F η).symm

theorem side_bounded (J : Finset Site) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Bounded (side l J f) :=
  (A.value_bounded G (observedSites Λ J) (localize_cont Λ hf) (M := 1) fun _ => hb _).comp l.project_meas

theorem side_on (J : Finset Site) (f : Ramp.Channel.Field → ℝ) :
    White.On J D (side l J f) :=
  l.push_pins (pins A J _)

theorem test_white (hJ : J ⊆ Λ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : DependsOn f (Λ : Set Site))
    {u : White.Sample → ℝ} (hu : White.On J D u) (hm : Bounded u)
    (hc : ∀ y, Continuous fun σ => u (σ,y)) :
    (∫ p, u p * f p.1 ∂θ) = ∫ p, u p * side l J f p ∂θ := by
  let v := u ∘ l.write
  let F := localize Λ f
  have hv := l.pull_pins hJ hu
  have hh : ∀ y, Continuous fun ξ => v (ξ,y) :=
    fun y => (hc (l.write (fun _ => XY.aligned 0,y)).2).comp (continuous_fill Λ XY.aligned)
  have he : u = fun p => v (l.project p) := funext fun p => (l.write_project hJ hu p).symm
  let m := fun p : Data ↥Λ K => v p * F p.1
  let n := fun p : Data ↥Λ K => v p * A.value G T F p
  have hM : UsesPins (observedSites Λ Λ) m := by
    intro ξ η y
    rw [show splice (observedSites Λ Λ) η ξ = ξ by funext j; simp [splice,j.property]]
  have hN : UsesPins T n := fun ξ η y => congrArg₂ (· * ·) (hv ξ η y) (pins A J F ξ η y)
  have hv' := hm.comp l.write_meas
  have hF : Continuous F := localize_cont Λ hf
  have hme : Measurable m := hv'.meas.mul (hF.measurable.comp measurable_fst)
  have hne : Measurable n := hv'.meas.mul (A.forecast_cont G T hF).measurable
  have he' (p : White.Sample) : f p.1 = F (l.project p).1 := (localize_eq hl p.1).symm
  rw [he]
  conv_lhs => arg 2; ext p; rw [he' p]
  refine (l.integral_project σ₀ betaChi_pos.le hme hM).trans
    (Eq.trans ?_ (l.integral_project σ₀ betaChi_pos.le hne hN).symm)
  rw [show observedSites Λ Λ = Finset.univ by ext j; simp [j.property]]
  obtain ⟨M,hb'⟩ := hv'.bound
  exact Bridge.Relative.replace_value A G T hv hv'.meas hb' hh hF (fun _ => hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end

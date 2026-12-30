module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Fourth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Calibration with unit target error suffices for a uniform second
moment of the entire masked mean. The bound may depend on the
auxiliary windows, chosen before the lookup precision. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

open Stress.Fixed.Construction.Mesh.Root.Block (center)

variable {ν : State} {K B D α C Δ : ℝ} {ψ : RealTest} {I : Type} [Fintype I]

theorem mask_second (r : Rates ν K B D) (g : Growth ν α C)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (e : Tag.Gain) (hΔ : Δ < 3) (f : I → RealTest) :
    ∃ freq₀ > (0:ℝ), ∀ freq ∈ Set.Ioc (0:ℝ) freq₀, ∃ δ > (0:ℝ),
    ∀ {J : Type} [Fintype J] (u : J → RealTest), ∃ V ≥ (0:ℝ),
    ∀ᶠ m : ℕ in atTop,
      let z := (width m:ℝ)^Δ
      ∀ {l : ℕ} {A : Type} [Fintype A] {P : Sensor (A × Tag.Bits) 0 l} {t : ℝ},
        Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
        (∫ σ, ‖Mask.vector ψ f u m z P 0 σ‖^2 ∂(freeCube (reference (combine m l))).toMeasure) ≤ V := by
  obtain ⟨a,ha,hw⟩ := Chain.window r g Current.bounded_twist h₀ hn e hΔ
  refine ⟨a,ha,fun freq hf => ?_⟩
  obtain ⟨δ,lo,hi,hδ,hlo,_,hc⟩ := hw freq hf.1 hf.2
  refine ⟨δ,hδ,?_⟩
  intro J _ u
  obtain ⟨V,hV,hv⟩ := Normalize.Coin.Pair.fourth g.free (Tag.menu ψ f) u Prod.snd
  refine ⟨2 * hi^2 * (1 + (1 + V)),by positivity,?_⟩
  filter_upwards [hc f u 1 zero_lt_one] with m hm
  intro z l A _ P t hr hp
  let π := freeCube (reference (combine m l))
  obtain ⟨b,hb,hb'⟩ := hm P hr.radius hp.1 hp.2.2 hr.ratio (window_free_exterior (combine m l))
  have hreg : Stair.Region π 0 (combine m l) 0 := by
    simpa only [π,reference,Stair.Region,center,smul_zero,zero_add] using
      window_free_exterior (combine m l)
  have h₁ := hv hreg.inside
  simp only [one_pow] at hb'
  exact mean_square (hlo.trans_le hb.1) hb.2 (Noise.average_continuous hp.1.vector.continuous ..)
    (Stair.continuous_readings ..) hb' h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end

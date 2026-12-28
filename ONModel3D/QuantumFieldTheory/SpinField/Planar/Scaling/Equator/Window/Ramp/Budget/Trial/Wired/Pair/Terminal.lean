module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # Two entrances with a common intact inner box

The two estimates for the hard magnetic arms use the same remaining
times as the ordinary four-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Arrival (average window)
open NonGaussian.Bridge.Chain.Signed (environment)
open Thermal.Length.Weak (fixed_nonneg)

variable {ν : State} {α C K δ : ℝ} {s d N : ℕ}

theorem terminal (h : Growth ν α C) (hK : 0 < K) (hp : Port.Bound ν K)
    (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s d : ℕ, 1 ≤ s → 4096*s ≤ d → ∀ᶠ N : ℕ in atTop,
    ∀ (u v : Option ↥(box N)),
      u ∈ inner (8*s) N → (∃ z, z ∉ inner (8*s) N ∧ (graph d N).jump z u ≠ 0) →
      v ∈ inner (8*s) N → (∃ z, z ∉ inner (8*s) N ∧ (graph d N).jump z v ≠ 0) →
    ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ i ∈ inner (8*s) N, q i = 1) →
      fixed (environment (graph d N) q) u (inner s N) *
        fixed (environment (graph d N) q) v (inner s N) ≤
      priceOf K D δ / axial ν s *
        average (graph d N) (box (3*s)) (sample N) u v q +
        (K^2 * δ) * response (graph d N) q u v := by
  obtain ⟨D,hD,hw⟩ := Joint.window h Current.bounded_twist
  refine ⟨D,hD,fun s d hs hd => ?_⟩
  filter_upwards [hp s d hs hd,hw s d hs hd] with N he hf
  intro u v hu hu' hv hv' q hq hq' hi
  rw [← leg_sq h.free]
  refine absorb _ _ _ _ _ _ (leg_pos h.free s) hK hD hδ ?_ (fixed_nonneg ..)
    (fixed_nonneg ..) (he q hq hq' hi u hu hu') (he q hq hq' hi v hv hv')
  rw [leg_sq h.free]
  exact hf q hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Measured
import Mathlib.Tactic.Linarith

/-! # Signed reverse comparison for the entropy of the critical plane

Only radii at least one require a separate straight-arm estimate. The
site bound handles all smaller radii. The dyadic increments of the corner
moment pay the uniform pressure of the half-disk in the finite secant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Potential (opening)
open Probe.Straight.Leakage (base)
open Variation.Wedge (moment)

variable {S : Finset Sweep.Site → ℝ} {M B C d E : ℝ}
    {A : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem extend (hs : StripEntropy S M) (ha : ∀ r ≥ (1:ℝ), excess S r (8*r) ≤ B) :
    ∃ D, 0 ≤ D ∧ ∀ r > 0, excess S r (8*r) ≤ D := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs.site 0 ∅)
  refine ⟨max B (16*M),le_max_of_le_right (by positivity),fun r hr => ?_⟩
  rcases le_total 1 r with hu | hu
  · exact le_max_of_le_left (ha r hu)
  have h₀ := cost_increment_bound hs.site hr.le le_rfl (by positivity : 0 ≤ 8*r)
  rw [zero_add,cost_zero] at h₀
  refine le_max_of_le_right ((sub_le_self _ (mul_nonneg (by positivity)
    (lineRate_nonneg hs.nonneg r))).trans (((le_abs_self _).trans h₀).trans ?_))
  have h₂ := mul_le_mul hu hu hr.le zero_le_one
  linarith only [mul_le_mul_of_nonneg_right h₂ hm]

theorem physical (h : Tube.Box S A R) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound A R ω C d)
    (hd : 0 < d) (ha : ∃ B, 0 ≤ B ∧ ∀ r > 0, excess S r (8*r) ≤ B)
    (hl : Potential.Power.Linear (Radial.mean S ∘ opening base))
    (hp : ∃ K, 0 ≤ K ∧ ∀ u > 0, u^2 * TwoSided.pressure S (Step.halfDisk u) 0 ≤ K) :
    (∀ z : ℝ, exp z ≤ 1 → Probe.Straight.Leakage S (opening z)) ∧
      Radial.Reverse S := by
  obtain ⟨hloss,habs,hu,hshort,harm⟩ :=
    Probe.Straight.Leakage.physical h hs hf he hc hw hd ha hl
  obtain ⟨K,hK,hp⟩ := hp
  exact ⟨hloss,time hs hf he hK hp habs (journal hs hu hshort harm)⟩

theorem plane (hν : IsFreeBoundaryState betaChi ν) (hr : Prior.Rectangle)
    (ha : ∀ r ≥ (1:ℝ), excess (entropy ν) r (8*r) ≤ B)
    (hm : ∀ n : ℕ, moment (entropy ν) (2^(n+1)) - moment (entropy ν) (2^n) ≤ E)
    (hl : Potential.Power.Linear (Radial.mean (entropy ν) ∘ opening base)) :
    (∀ z : ℝ, exp z ≤ 1 → Probe.Straight.Leakage (entropy ν) (opening z)) ∧
      Radial.Reverse (entropy ν) := by
  obtain ⟨_,_,hc,hd,hw⟩ := hr
  have h := Plane.box hν
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hK,hhalf⟩ := Radial.half_bound h hs he hc hw
  exact physical h hs hf he hc hw hd (extend hs ha) hl
    (Variation.Wedge.uniform hs hf he hK hhalf ha hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end

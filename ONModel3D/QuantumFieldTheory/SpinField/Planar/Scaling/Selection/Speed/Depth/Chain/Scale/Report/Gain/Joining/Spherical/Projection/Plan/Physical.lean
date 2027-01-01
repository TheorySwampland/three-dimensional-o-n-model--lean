module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Power
import Mathlib.Tactic.Positivity

/-! Choose both primary ladders at powers of the same integer ratio.
After the scale choice the input may be calibrated to any positive
tolerance by passing to a common neighborhood on the real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass dimension)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)

namespace Channel

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

open Coordinate

open Equator.Rigid (normalizedKernel)
open Mark (negative)
open Mark.Orbit (push)

variable {t : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X t)
    (h : Even X)

local notation "W" => Mass X.F u
local notation "U" => low Q Δ p

variable [FiniteDimensional ℝ (low Q Δ Δ)] {B : Mark.Book κ} {J : Mark.Space ℝ →ₗ[ℝ] ℝ}
    (he : X.F.ends = B.ends) (ha : Mark.Agrees J (normalizedKernel Q) Δ) (hs : Mark.Similar J)
    (hi : Mark.Orbit.Invariant B ℝ) (hg : Mark.Keeps J negative)

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem window {t : Atlas.Column.Kit X.F u Δ η} :
    ∀ᶠ v in 𝓝 X.base, |dimension X.o η v - Δ| ≤ t.σ := by
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  simpa only [Real.dist_eq,Supply.base] using (Metric.tendsto_nhds.mp ht _ t.pos).mono
    (fun _ h => h.le)

include he ha hs hi hg in
theorem physical (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hθ : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d)
    {w : ℕ} (hw : X.F.period = (3:ℝ)^w) {σ : ℝ} (hσ : 0 < σ) (k D : ℝ) :
    let N : ℕ := 3^(w*X.F.long)
    let ev := physical_even X he ha hs hi hg
    ∃ r : Tower.Cost k, D ≤ r.D ∧ ∀ᶠ n : ℕ in atTop,
      r.Good (N^n) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 X.base,
        |dimension X.o η v-Δ| ≤ t.σ ∧
        (backgroundAt X s hp c ev).Fits (N^n) n v d r.c r.C r.K e ∧
        (responseAt X s hp c ev).Fits (N^n) n v (3+4*θ) r.c r.C r.K e := by
  let ev := physical_even X he ha hs hi hg
  have hspin := equivariant X s he ha hs hi hg
  have hn := (Precision.Seed.Bare.Rooted.ratio_three hw).symm
  have hf := background_printed X s hp c (center X s ev) (full X s ev)
    hd hu hn (gate X s ev) (even_fit X s hp ev hspin)
  have h₁ := response_printed X s hp c (minus X s ev)
    hd hu hΔ hθ hγ hn (odd_fit X s hp ev hspin)
  obtain ⟨r,hr,hf'⟩ := Tower.Course.common hf h₁
    (Precision.Seed.Bare.Rooted.odd_ratio hw X.large).1 hσ k D
  refine ⟨r,hr,?_⟩
  filter_upwards [hf'] with n h₀
  exact ⟨h₀.1,fun e he' => (window X (t := t)).and (h₀.2 e he')⟩

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

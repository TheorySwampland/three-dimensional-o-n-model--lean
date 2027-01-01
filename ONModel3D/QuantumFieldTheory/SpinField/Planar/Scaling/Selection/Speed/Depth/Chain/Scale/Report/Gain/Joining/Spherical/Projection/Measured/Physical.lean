module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Sample
import Mathlib.Tactic.Positivity

/-! Combine a common measured column with the analytic graph
table. The chart growth and the microscopic tolerance are chosen
in the order required by the pressure argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

open Footprint
open Registration

variable {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {t : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X t}
    (j : SeedPair M s f μ₀)

local notation "Z" => Table.Map X.F.Tone

open Mark (negative)
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)

variable [FiniteDimensional ℝ (low Q Δ Δ)]
    (ev : Coordinate.Even X)
    (hs : ∀ x : Mass X.F u, X.m.Q (push negative x) = Coordinate.spin s p (X.m.Q x))

include hs in
theorem physical (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d)
    {w : ℕ} (hw : X.F.period = (3:ℝ)^w) (hr : F.ratio.val = X.F.ratio.val)
    {σ : ℝ} (hσ : 0 < σ)
    (K H : ℝ) (l : Critical.Spacing) (R H' k D : ℝ) :
    let b : ℕ := 3^(w*X.F.long)
    ∃ A : ℝ, ∃ r : Cost k, D ≤ r.D ∧ 4*r.C ≤ r.K ∧ ∀ᶠ m : ℕ in atTop,
      r.Good (b^(m+1)) σ ∧ ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 X.base,
        Proper X s j v ∧ Patch.Prepared X M K H l m v A ∧
        Admission X s hp (Channel.center X s ev) (full X s ev) j (minus X s ev)
          (N Graph) r θ R A H' (b^(m+1)) (m+1) v e := by
  obtain ⟨A,hA⟩ := Patch.prepare X M K H l hr hu hd s.positive (s.small.trans one_lt_two)
  have hn := (Precision.Seed.Bare.Rooted.ratio_three hw).symm
  obtain ⟨r,hD,hC,hb⟩ := simultaneous X s hp (Channel.center X s ev) (full X s ev) j
    (minus X s ev) (N Graph) R A H' k D hd hu hΔ hg hγ hσ (gate X s ev)
    (even_fit X s hp ev hs) (odd_fit X s hp ev hs) hn
      (Precision.Seed.Bare.Rooted.odd_ratio hw X.large).1
  refine ⟨A,r,hD,hC,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hb] with m hm
  exact ⟨hm.1,fun e he => (proper X s j hs).and ((hA m).and (hm.2 e he))⟩

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

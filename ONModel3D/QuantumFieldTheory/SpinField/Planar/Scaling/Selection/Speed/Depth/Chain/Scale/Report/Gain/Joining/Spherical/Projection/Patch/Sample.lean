module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Gauge

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Follow

/-! Choose the edge price before choosing the stride. Closeness of
the measured tables is needed only for a fixed finite stride. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


open Atlas (Cell)
open Calibration.High
open Network.Eliminate (low)
open Network.Flow.Slot (Mass)
open Critical

variable {m : ℕ} {H : ℝ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.State E (N Graph)

set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open Network.Flow.Slot (dimension)

structure Prepared (M : Model F) (K H : ℝ) (t : Spacing)
    (m : ℕ) (v : Table.Map X.F.Tone) (D : ℝ) : Prop where
  one : 1 ≤ D
  tracks : ∀ {n b : ℕ} (h : Link M K (X.m.a*X.F.ratio.val^3) t n b m)
      (a : Outlet M K (X.m.a*X.F.ratio.val^3) H t (n*b)) (q : Outlet M K (X.m.a*X.F.ratio.val^3) H t n) (x : Cell (n*b)) (z : Point 2),
    Carrier.Tracks X.m.Q X.m.S (Acceleration.motion X.m (m+1)) (Band.deliver X (m+1) v z)
      (edge X h a q x z v (dimension X.o η v)) D ((X.F.ratio.val^(m+1))^(-d))

theorem prepare (M : Model F) (K H : ℝ) (t : Spacing) (hr : F.ratio.val = X.F.ratio.val)
    (hp : p ≤ 3) (hd : 3 < d) (hΔ : 0 < Δ) (hΔ' : Δ < 2) :
    ∃ D : ℝ, ∀ m : ℕ, ∀ᶠ v in 𝓝 X.base, Prepared X M K H t m v D := by
  obtain ⟨C,hC⟩ := Stream.fees X
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  have he := ht.eventually (Icc_mem_nhds hΔ hΔ')
  refine ⟨edgeCost X M K H C t,fun m => ?_⟩
  filter_upwards [hC,he,Stream.window X hp hd (m+1)] with v hv hv' hw
  exact ⟨le_max_left ..,fun h a q x z => tracks X h a q x z hr hv hw hv'.1 hv'.2⟩

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

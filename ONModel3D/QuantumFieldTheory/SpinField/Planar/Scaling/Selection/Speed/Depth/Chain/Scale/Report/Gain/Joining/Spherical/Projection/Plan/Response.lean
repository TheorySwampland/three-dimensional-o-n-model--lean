module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Scale

/-! The same menu and the same radius supply the normalized odd
response. No change to the outer labels is needed. -/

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

variable {t : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X t)
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W) {N : ℕ}

variable [FiniteDimensional ℝ (low Q Δ Δ)]

def response : Tower.Course (Table.Map X.F.Tone) (First.first s hp) V where
  q := readOdd X s hp a
  s := repOdd X s hp a
  j v := restricted X a (First.off s hp) (First.small s hp) (injection X c v)
  T := moveOdd X a

theorem response_printed (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ + 4*θ ≤ d) (hn : (N:ℝ) = X.F.ratio.val)
    (hf : a.Fits (First.off s hp) X.m.Q) :
    (response X s hp c a).Printed X.base N (3+4*θ) := by
  obtain ⟨ρ,hρ,C,hC,hw⟩ := odd X s hp a hd hu hΔ hg hγ hf
  refine ⟨⟨restricted X a (First.off s hp) (First.small s hp) c.lift,
    restricted_limit X c a _ _,odd_project X c a _ _ hf⟩,ρ,hρ,C,hC,?_⟩
  filter_upwards [hw] with n hn'
  exact hn'.mono fun v hv => hv (N^n) (by rw [Nat.cast_pow,hn])

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

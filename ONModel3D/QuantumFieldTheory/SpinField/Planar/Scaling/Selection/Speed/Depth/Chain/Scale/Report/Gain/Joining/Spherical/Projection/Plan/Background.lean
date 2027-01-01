module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Cost

/-! Combine a projected sine menu with the even channel, keeping
the scalar output throughout the pressure expansion. -/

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

def background : Tower.Course (Table.Map X.F.Tone) (evenSpace s hp) W where
  q := readEven X s hp a o
  s := repEven X s hp a o
  j v := micro X o (evenBand s hp) (injection X c v)
  T := moveEven X a o

theorem background_printed (hd : 3 < d) (hu : p ≤ 3) (hn : (N:ℝ) = X.F.ratio.val)
    (g : Tower.Gate a o) (hf : a.Fits (evenBand s hp) X.m.Q) :
    (background X s hp c a o).Printed X.base N d := by
  obtain ⟨ρ,hρ,C,hC,hw⟩ := even X s hp a o hd hu g hf
  refine ⟨⟨micro X o (evenBand s hp) c.lift,micro_limit X c o _,even_project X c a o _ g hf⟩,
    ρ,hρ,C,hC,?_⟩
  filter_upwards [hw] with n hn'
  exact hn'.mono fun v hv => hv (N^n) (by rw [Nat.cast_pow,hn])

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

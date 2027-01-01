module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Inlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Gauge

/-! Use the same finite sine menu on the measured arc as at the
base. Only its image under the sector coordinates is required to
be an exact right inverse at the base. -/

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

local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

def injection (v : Table.Map X.F.Tone) := c.injection (dimension X.o η v)

theorem tends : Tendsto (injection X c) (𝓝 X.base) (𝓝 c.lift) := by
  have ht := X.gauge.dimension_analytic.continuousAt.tendsto
  rw [X.gauge.height] at ht
  rw [← c.at_base]
  exact c.analytic.continuousAt.tendsto.comp ht

variable {V W J H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : Projection.Section (Mass X.F u) V) (o : Projection.Section (Mass X.F u) W)
    (b : Projection.Section (low Q Δ p) J) (r : Projection.Section J H)

def micro (f : U →L[ℝ] E) := o.pull.comp (f.comp b.push)

theorem micro_limit :
    Tendsto (fun v => micro X o b (injection X c v)) (𝓝 X.base) (𝓝 (micro X o b c.lift)) := by
  let M : (U →L[ℝ] E) →L[ℝ] (J →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ J E W o.pull).comp
      ((ContinuousLinearMap.compL ℝ J U E).flip b.push)
  exact (M.continuous.tendsto _).comp (tends X c)

theorem even_project (g : Tower.Gate a o) (h : a.Fits b X.m.Q) (x : J) :
    Tower.Gate.low a o (a.read b X.m.Q) (micro X o b c.lift x) = x := by
  change a.read b X.m.Q (a.pull (o.push (o.pull (c.lift (b.push x))))) = x
  rw [g.absorb,h.lift,c.project,b.identity]

def restricted (f : U →L[ℝ] E) := (micro X a b f).comp r.push

theorem restricted_limit :
    Tendsto (fun v => restricted X a b r (injection X c v)) (𝓝 X.base)
      (𝓝 (restricted X a b r c.lift)) := by
  exact (((ContinuousLinearMap.compL ℝ H J V).flip r.push).continuous.tendsto _).comp
    (micro_limit X c a b)

theorem odd_project (h : a.Fits b X.m.Q) (x : H) :
    r.pull.comp (a.read b X.m.Q) (restricted X a b r c.lift x) = x := by
  change r.pull (a.read b X.m.Q (a.pull (c.lift (b.push (r.push x))))) = x
  rw [h.lift,c.project,b.identity,r.identity]

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

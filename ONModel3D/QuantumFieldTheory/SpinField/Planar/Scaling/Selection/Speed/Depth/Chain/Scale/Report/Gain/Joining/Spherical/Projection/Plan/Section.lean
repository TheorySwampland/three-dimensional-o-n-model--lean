module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Response
import Mathlib.Tactic.Linarith

/-! Choose full even and centered odd spaces for the transmitted
graphs. The microscopic input is exactly the sine observation even
before the vacuum has been taken out. -/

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

abbrev center := (graph X s h).projection 1 (by norm_num)
abbrev full := (graph X s h).split 1 (by norm_num)
abbrev minus := (graph X s h).projection (-1) (by norm_num)

theorem gate : Tower.Gate (center X s h) (full X s h) :=
  ⟨(graph X s h).forget 1 (by norm_num)⟩

abbrev backgroundAt := background X s hp c (center X s h) (full X s h)

variable (hs : ∀ x : Mass X.F u, X.m.Q (push negative x) = Coordinate.spin s p (X.m.Q x))

include hs
theorem even_fit : (center X s h).Fits (evenBand s hp) X.m.Q :=
  Signed.Data.fit _ 1 _ (by norm_num) X.m.Q hs (mass_eq X s hp) (empty X s hp)

theorem odd_fit : (minus X s h).Fits (First.off s hp) X.m.Q :=
  Signed.Data.fit _ (-1) _ (by norm_num) X.m.Q hs (mass_eq X s hp) (empty X s hp)

theorem measured {v : Table.Map X.F.Tone} (hv : |dimension X.o η v-Δ| ≤ t.σ)
    (ε : ℝ) (he : ε^2 = 1) (y : (Coordinate.radial s hp).space ε) :
    (graph X s h).part ε (injection X c v y.val) = injection X c v y.val := by
  refine (graph X s h).whole_fixed ε he ?_
  have hy := (Coordinate.radial s hp).sign ε he y.val
  rw [((Coordinate.radial s hp).mem _ _).mp y.property] at hy
  change Coordinate.spin s p y.val = ε • y.val at hy
  change push negative (c.injection _ _) = ε • c.injection _ _
  rw [c.intertwines _ hs hv,hy,map_smul]

theorem background_input {v : Table.Map X.F.Tone} (hv : |dimension X.o η v-Δ| ≤ t.σ)
    (y : evenSpace s hp) :
    (full X s h).push ((backgroundAt X s hp c h).j v y) = injection X c v y.val :=
  measured X s hp c h hs hv 1 (by norm_num) y

abbrev responseAt := response X s hp c (minus X s h)

theorem response_input {v : Table.Map X.F.Tone} (hv : |dimension X.o η v-Δ| ≤ t.σ)
    (y : First.first s hp) :
    (minus X s h).push ((responseAt X s hp c h).j v y) = injection X c v y.val.val := by
  let x := injection X c v y.val.val
  have hm := measured X s hp c h hs hv (-1) (by norm_num) y.val
  have hx : x ∈ (graph X s h).whole (-1) := ((graph X s h).mem_whole _ _).mpr hm
  have hz := (graph X s h).odd_zero ⟨x,hx⟩
  change (graph X s h).part (-1) ((graph X s h).center x) = x
  change (graph X s h).value x = 0 at hz
  rw [Signed.Data.center_apply,hz,zero_smul,sub_zero]
  exact hm

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

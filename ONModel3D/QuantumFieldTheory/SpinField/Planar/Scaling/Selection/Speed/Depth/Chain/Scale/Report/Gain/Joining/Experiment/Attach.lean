module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lenses

/-! The actual remote sensor is a function of its own finite spin support.
Every central tile lies strictly on the other side of the radial cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical MeasureTheory Filter Reference
open Recovery.Smooth.Exterior
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child)
open Recovery.Strong.Mesh (field)
open Translation.Placement
open Planar.Recovery (location)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m k L s N : ℕ} {Z : Finset Site}
    {Δ : ℝ} {p : Decoder Index A} {J : Finset Index}
    {S : LatticeFamily} {b : Spacing → Spacing}

namespace Pixels


variable {g : Lenses Z N}

namespace Placed

variable (h : Placed m k L s g J) (hS : IsRawField S) (hp : Uses p J)

def patch (b : Spacing → Spacing) (Δ : ℝ) :
    Patch A (ancestor m (k+2)) Z N (Chain.radius m L s) where
  set i hi ui := (points_finite (h.compact _ hi ui) (m := m) (n := k+2)
    (z := i) (L := J) (a := coarse m L s k)).toFinset
  law i hi ui := sensor Δ m (k+2) p (g _ hi ui) S b (coarse m L s k) i
  measurable _ _ _ x := sensor_measurable hS x
  support i hi ui σ τ he :=
    sensor_support (g := g _ hi ui) (m := m) (n := k+2)
      (a := coarse m L s k) (z := i) hS hp
      (fun x hx => he x (by simpa only [Set.Finite.mem_toFinset] using hx))
  disjoint i j hi hj ui uj x hi' hj' := by
    simp only [Set.Finite.mem_toFinset] at hi' hj'
    by_contra hne
    exact Set.disjoint_left.mp (h.separated (hi := hi) (hj := hj) (ui := ui) (uj := uj) hne)
      hi' hj'
  avoids i hi ui j hj x hx he :=
    (not_lt.mpr (h.remote i hi ui x (by simpa only [Set.Finite.mem_toFinset] using hx))) (Reading.center_point hj he)

end Placed
end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

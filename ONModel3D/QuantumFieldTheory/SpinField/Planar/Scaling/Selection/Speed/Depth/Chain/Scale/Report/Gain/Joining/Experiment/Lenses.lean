module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Sensor

/-! Prepare the remote supports from compact tests. Internal disjointness
is read from the reflected addresses of one and the same chart. -/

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

abbrev Lenses (Z : Finset Site) (N : ℕ) := ∀ z ∈ Z, z ∉ box N → Index → SpinTest 2

variable {g : Lenses Z N}

abbrev coarse (m L s k : ℕ) := Meet.Restart.mesh (Chain.radius m L (s+(k+1)))


structure Placed (m k L s : ℕ) (g : Lenses Z N) (J : Finset Index) : Prop where
  compact : ∀ z hz hn i, HasCompactSupport ⇑(g z hz hn i)
  reflects : ∀ z hz hn, Reflects (g z hz hn)
  distinct : ∀ i j hi hj ui uj, ancestor m (k+2) i ≠ ancestor m (k+2) j →
    Disjoint (points m (k+2) i (g (ancestor m (k+2) i) hi ui) J (coarse m L s k))
      (points m (k+2) j (g (ancestor m (k+2) j) hj uj) J (coarse m L s k))
  remote : ∀ i hi ui x, x ∈ points m (k+2) i (g (ancestor m (k+2) i) hi ui) J (coarse m L s k) →
    (N:ℝ)+1 ≤ ‖location (pixelMesh m (coarse m L s k)) x‖

namespace Placed

variable (h : Placed m k L s g J)

include h in
theorem separated {i j : Site} {hi : ancestor m (k+2) i ∈ Z} {hj : ancestor m (k+2) j ∈ Z}
    {ui : ancestor m (k+2) i ∉ box N} {uj : ancestor m (k+2) j ∉ box N} (he : i ≠ j) :
    Disjoint (points m (k+2) i (g (ancestor m (k+2) i) hi ui) J (coarse m L s k))
      (points m (k+2) j (g (ancestor m (k+2) j) hj uj) J (coarse m L s k)) := by
  by_cases hh : ancestor m (k+2) i = ancestor m (k+2) j
  · have hv : g (ancestor m (k+2) j) hj uj = g (ancestor m (k+2) i) hi ui := by
      generalize ancestor m (k+2) i = u at *
      generalize ancestor m (k+2) j = v at *
      subst v
      rfl
    rw [hv]
    exact points_disjoint (h.reflects _ _ _) hh he
  exact h.distinct i j hi hj ui uj hh

end Placed
end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

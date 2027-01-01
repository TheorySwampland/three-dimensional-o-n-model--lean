module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Neighborhood
import Mathlib.Tactic.Linarith

/-! Any finite menu consisting of supported placements yields the
registration used in both the pressure and its absolute estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


variable {J : Type} {hb : 0 < b}


structure Labels (n b : ℕ) (ha : 0 ≤ A) (hb : 0 < b) (J : Type) where
  domain : Finset J
  label : J → Finset (Object (Cell (n*b)))
  site : J → Finset (Cell n)
  inside : ∀ j ∈ domain, label j ∈ source n b A ha
  move : ∀ j ∈ domain, Move hb (label j) (site j)

namespace Labels

variable (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A)

def registration (q : Labels n b ha hb J) (hn : 0 < n) (hb' : 3 ≤ b) (hA : 16 ≤ A) :
    Fusion.Registration (blocks (graph (close n b A ha))) (source n b A ha)
      (contact n A ha) (active n A ha) J :=
  register _ _ _ q.domain q.label q.site q.inside
    (fun j hj => (q.move j hj).connected hn hb' hA (q.inside _ hj))
    (fun i hi j hj => (q.move i hi).preserves (q.move j hj) hn hA
      (q.inside _ hi) (q.inside _ hj))

include hn hb' in
theorem tracks_grid :
    Tracks (blocks (contact (n*b) A ha)) (graph (close n b A ha)) :=
  tracks fun _ _ => proximity hn hb'

include hn hA in
theorem adjacent (hb : 0 < b) :
    ∀ i ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha),
      ∀ j ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha),
      (graph (close n b A ha)).clash i j →
      ∃ x ∈ Fusion.projected id (Cell.parent hb) i,
      ∃ y ∈ zone A x, y ∈ Fusion.projected id (Cell.parent hb) j :=
  projected_reach active_connected (K := contact n A ha)
    (fun _ _ => parent_close (by linarith) hn hb) fun _ _ => mem_zone

end Labels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end

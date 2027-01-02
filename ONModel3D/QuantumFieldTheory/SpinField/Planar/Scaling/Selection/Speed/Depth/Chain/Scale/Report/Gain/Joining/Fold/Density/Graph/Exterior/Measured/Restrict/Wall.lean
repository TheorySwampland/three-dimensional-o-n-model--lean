module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weight
import Mathlib.Tactic.Abel

/-! Recover the entire finite template matrix on the restricted reader. Both readers then use exactly the same inverse, even before taking coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book token)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open Reconcile
open Graph.Measure (Agrees Supported)
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction} {P : ℕ}
    {O : Multiset Flow.Mark.Leg → Prop} {X Y : Space Direction}


variable [Fintype κ] (he : F.ends = b.ends)

include he in
theorem Same.probe (hx : Same (Endpoint.length F) L L' X) (g : Sphere) (i : κ) :
    L' (b.rear Direction g i * X) = L (b.rear Direction g i * X) := by
  rw [Flow.Joint.Density.Wall.rear he,sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc,map_smul,map_smul,hx.tested _ (Endpoint.outer_length F k)]

variable (h : Agrees L L' O (2*Endpoint.length F))
include he h

theorem inner (g : Sphere) (i : κ) :
    Same (Endpoint.length F) L L' (b.front Direction g i) := by
  rw [Flow.Joint.Density.Wall.front he]
  refine Same.sum fun k _ => ?_
  exact (short h (w := (F.ends.inner k).at F.ends.unit g)
    (Endpoint.inner_length F k)).smul _

theorem matrix (g : Sphere) : pairing b L' g = pairing b L g := by
  ext i j : 1
  exact (inner he h g j).probe he g i

theorem inverse [DecidableEq κ] (g : Sphere) : dual b L' g = dual b L g := by
  rw [dual,matrix he h,dual]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict
end

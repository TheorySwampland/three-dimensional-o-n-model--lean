module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Bound.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Pass

/-! A projected chain adds at most one template to the maximal word length. Its complete output agrees on both readers when two extra template slots are reserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Bound

open Finset Network Network.Flow
open Flow.Mark (Book Space Leg token)
open WordJet (Direction)
open scoped Classical

variable {m n P : ℕ} {X Y : Space Direction} {O : Multiset Leg → Prop}

open Reconcile.Endpoint (length)
open Reconcile.Dynamic (dual state rule packet)
open Exterior.Measured.Restrict
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction}

variable (he : F.ends = b.ends)
include he

omit [DecidableEq κ] in
theorem front (q : Sphere) (i : κ) : Short (length F) (b.front Direction q i) := by
  rw [Flow.Joint.Density.Wall.front he]
  refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ?_
  let w := (F.ends.inner d).at F.ends.unit q
  rw [← reproduce]
  exact supported (Or.inl ((cardinality w).le.trans (Reconcile.Endpoint.inner_length F d)))

theorem chain (hx : Short n X) (q : Sphere) (m : ℕ) :
    Short (1+length F+n) (packet b L (dual b L) F.ratio q X m) := by
  induction m with
  | zero => exact hx.mono (Nat.le_add_left ..)
  | succ m ih =>
    rw [packet,Reconcile.Dynamic.erase]
    exact Submodule.sub_mem _ ih (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((front he _ i).mono (by omega)))

theorem operation (hx : Short n X) (i : Item) :
    Short (1+length F+n) (rule b L (dual b L) F.ratio i X) := by
  rcases i with z|⟨z,r,j⟩
  · exact ((Short.single z).mul hx).mono (by omega)
  exact chain he hx _ _

theorem same (h : Agrees L L' O P) (hx : Short n X) (hP : n+2*length F ≤ P) (i : Item) :
    rule b L' (dual b L') F.ratio i X = rule b L (dual b L) F.ratio i X := by
  rcases i with _|⟨z,r,j⟩
  · rfl
  have hs := previous (h.extend hP) (hx.mixed O)
  simpa only [Touch.through_apply,rule] using
    (pass he (h.reduce (show 2*length F ≤ P by omega)) hs (z,r) (j+1)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Bound
end

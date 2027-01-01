module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Direction

/-! The mesh involution acts on the cell set and on the two spherical
graph coordinates. The ordinary coordinate uses the oriented frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 140000
open Spherical.Projection

def mirror (t : Finset (Cell n)) := t.image Cell.mirror

theorem mirror_twice (t : Finset (Cell n)) : mirror (mirror t) = t := by
  rw [mirror,mirror,image_image,show Cell.mirror ∘ Cell.mirror = (id : Cell n → Cell n)
    from funext Cell.mirror_mirror,image_id]

theorem mirror_live {t : Finset (Cell n)} (ht : t ∈ active n A ha) :
    mirror t ∈ active n A ha := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
  have h (x y : Cell n) (he : (contact n A ha).clash x y) :
      (contact n A ha).clash x.mirror y.mirror := by
    change dist x.mirror.center y.mirror.center ≤ A/n
    rw [Cell.center_mirror,Cell.center_mirror,flip_dist]
    exact he
  have h' := image_connected (p := Cell.mirror) (active_connected _ ht) h
  exact (congrArg (fun d => (contact n A ha).Connected
    (@Finset.image _ _ d Cell.mirror t)) (Subsingleton.elim _ _)).mp h'

def spatial (n : ℕ) (ha : 0 ≤ A) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Canvas.Reversal (canvas n ha) (fun _ => Spherical.Projection.Carrier.Common E) Cell.mirror where
  twice := Cell.mirror_mirror
  valid t ht := (congrArg (fun d => @Finset.image _ _ d Cell.mirror t ∈ active n A ha)
    (Subsingleton.elim _ _)).mp (mirror_live ht)
  map _ _ := Reflected.change Reflected.action

theorem spatial_at (v : Body n ha (Spherical.Projection.Carrier.Common E)) {t : Finset (Cell n)}
    (ht : t ∈ active n A ha) :
    Record.coordinate t ((spatial n ha E).isometry v) =
      Reflected.change Reflected.action (Record.coordinate (mirror t) v) := by
  refine ((spatial n ha E).entry t ht v).trans ?_
  exact congrArg (fun d => Reflected.change Reflected.action
    (Record.coordinate (@Finset.image _ _ d Cell.mirror t) v)) (Subsingleton.elim _ _)

theorem spatial_twice (v : Body n ha (Spherical.Projection.Carrier.Common E)) :
    (spatial n ha E).isometry ((spatial n ha E).isometry v) = v := by
  refine (canvas n ha).equal ℝ (fun _ => Spherical.Projection.Carrier.Common E) fun i hi => ?_
  change Record.coordinate i ((spatial n ha E).isometry _) = Record.coordinate i v
  rw [spatial_at _ hi,spatial_at _ (mirror_live hi),mirror_twice]
  have h (z : Spherical.Projection.Carrier.Common E) : Reflected.change Reflected.action
      (Reflected.change Reflected.action z) = z := by
    change ((z.1.1,Reflected.reflect (Reflected.reflect z.1.2)),
      Reflected.reflect (Reflected.reflect z.2)) = z
    rw [Reflected.twice,Reflected.twice]
  exact h _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end

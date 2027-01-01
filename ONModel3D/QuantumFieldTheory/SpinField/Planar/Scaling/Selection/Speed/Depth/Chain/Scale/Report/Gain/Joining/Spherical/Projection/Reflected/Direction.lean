module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Child

/-! Parent and child use the same side of the sphere. Coordinates
on the regular component are already in the oriented chart, so
only the two spherical representatives must be reflected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Reflected

open Network Network.Flow
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open Atlas (Space Cell)
open Registration (Model)
open scoped Classical

variable {κ I : Type} {F : Frame κ} {M : Model F} {D B s : ℝ}
    {q : I → Space} {S : Finset I} {g : Graph} {w : Space} {n : ℕ}

open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)

open Atlas (half)
variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {b : ℕ}

def side (i : Cell n) : N Graph ≃ₗᵢ[ℝ] N Graph :=
  if i.center ∈ half then LinearIsometryEquiv.refl ℝ _ else action

theorem side_twice (i : Cell n) (x : N Graph) : side i (side i x) = x := by
  unfold side
  split
  · rfl
  exact twice x

theorem side_mirror (i : Cell n) (x : N Graph) : side i.mirror (reflect x) = side i x := by
  rw [side,side,Cell.mirror_side]
  by_cases h : i.center ∈ half
  · rw [ite_eq_right (not_not.mpr h),ite_eq_left h]
    exact twice x
  rw [ite_eq_left h,ite_eq_right h]
  rfl

theorem side_parent (hb : 0 < b) (i : Cell (n*b)) : side (Cell.parent hb i) = side i := by
  obtain ⟨⟨y,j⟩,rfl⟩ := (Cell.split n b).surjective i
  change side (Cell.parent hb (y.child j)) = side (y.child j)
  rw [Cell.parent_child,side,side,Orientation.same]

theorem choose_parent (hb : 0 < b) (i : Cell (n*b)) :
    Orientation.choose (Cell.parent hb i) = Cell.parent hb (Orientation.choose i) := by
  obtain ⟨⟨y,j⟩,rfl⟩ := (Cell.split n b).surjective i
  change Orientation.choose (Cell.parent hb (y.child j)) = Cell.parent hb (Orientation.choose (y.child j))
  rw [Cell.parent_child,Orientation.choose,Orientation.choose,Orientation.same]
  split
  · rw [Cell.parent_child]
  rw [Orientation.parent_mirror,Cell.parent_child]

theorem side_project (M : Model F) (s : ℝ) (i : Cell n) (x : N Graph) :
    project M Cell.center s {Orientation.choose i} (side i x) =
      side i (project M Cell.center s {i} x) := by
  unfold side Orientation.choose
  split
  · rfl
  simpa only [Finset.image_singleton] using! project_reflect M s {i} x

theorem side_neg (i : Cell n) (x : N Graph) : side i (neg x) = neg (side i x) := by
  unfold side
  split
  · rfl
  exact commute x

def change (f : N Graph ≃ₗᵢ[ℝ] N Graph) : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E where
  toLinearEquiv := ((LinearEquiv.refl ℝ E).prodCongr f.toLinearEquiv).prodCongr f.toLinearEquiv
  norm_map' x := by
    change ‖((x.1.1,f x.1.2),f x.2)‖ = _
    simp only [Prod.norm_def,f.norm_map]

theorem change_apply (f : N Graph ≃ₗᵢ[ℝ] N Graph) (x : Carrier.Common E) :
    change f x = ((x.1.1,f x.1.2),f x.2) := rfl

theorem change_total (f : N Graph ≃ₗᵢ[ℝ] N Graph) (x : Carrier.Common E) :
    Carrier.total (change f x) = f (Carrier.total x) :=
  (map_add f x.1.2 x.2).symm

theorem direction_twice (i : Cell n) (x : Carrier.Common E) :
    change (side i) (change (side i) x) = x := by
  rw [change_apply,change_apply]
  simp only [side_twice]

theorem direction_mirror (i : Cell n) (x : Carrier.Common E) :
    change (side i.mirror) (change action x) = change (side i) x := by
  change ((x.1.1,side i.mirror (reflect x.1.2)),side i.mirror (reflect x.2)) = _
  rw [side_mirror,side_mirror]
  rfl

end Reflected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

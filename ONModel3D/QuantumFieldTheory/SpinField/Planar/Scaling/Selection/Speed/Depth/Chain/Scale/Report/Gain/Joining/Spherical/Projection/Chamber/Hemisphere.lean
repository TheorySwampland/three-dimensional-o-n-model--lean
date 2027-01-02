module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Direction

/-! The chart choice acts within each signed graph space. Both
hemispheres use a common local coordinate in the singleton port. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

open Atlas (Cell)

def induced (ε : ℝ) (f : N Graph ≃ₗᵢ[ℝ] N Graph) (hf : Function.Involutive f)
    (hs : ∀ y, f (Polarity.neg y) = Polarity.neg (f y)) :
    ↥(sheet ε) ≃ₗᵢ[ℝ] ↥(sheet ε) := by
  let F : ↥(sheet ε) → ↥(sheet ε) := fun y => ⟨f y.val,(mem _).mpr (by
    rw [← hs,(mem _).mp y.property,map_smul])⟩
  have hh : Function.Involutive F := fun y => Subtype.ext (hf y.val)
  exact
    { toFun := F
      invFun := F
      left_inv := hh
      right_inv := hh
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul f c x.val)
      norm_map' := fun x => f.norm_map x.val }

def reversal (ε : ℝ) : ↥(sheet ε) ≃ₗᵢ[ℝ] ↥(sheet ε) :=
  induced ε Reflected.action Reflected.twice Reflected.commute

def side (ε : ℝ) {n : ℕ} (i : Cell n) : ↥(sheet ε) ≃ₗᵢ[ℝ] ↥(sheet ε) :=
  induced ε (Reflected.side i) (Reflected.side_twice i) (Reflected.side_neg i)

theorem side_apply {n : ℕ} (i : Cell n) (y : sheet ε) :
    (side ε i y).val = Reflected.side i y.val := rfl

theorem side_mirror {n : ℕ} (i : Cell n) (y : sheet ε) :
    reversal ε (side ε i.mirror y) = side ε i y := by
  apply Subtype.ext
  change Reflected.reflect (Reflected.side i.mirror y.val) = Reflected.side i y.val
  apply Reflected.action.injective
  change Reflected.reflect (Reflected.reflect _) = Reflected.reflect _
  have hh := Reflected.side_mirror i (Reflected.side i y.val)
  rw [Reflected.side_twice] at hh
  rw [Reflected.twice]
  exact (congrArg (Reflected.side i.mirror) hh).symm.trans (Reflected.side_twice i.mirror _)

theorem rotation_mirror {n : ℕ} (i : Cell n) (x : State E (sheet ε)) :
    rotate (reversal ε) (rotate (side ε i.mirror) x) = rotate (side ε i) x := by
  simp only [rotate_apply,side_mirror]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

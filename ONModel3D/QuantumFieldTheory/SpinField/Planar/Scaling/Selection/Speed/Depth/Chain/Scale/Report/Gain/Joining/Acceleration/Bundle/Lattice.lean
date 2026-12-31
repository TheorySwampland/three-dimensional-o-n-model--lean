module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Geometry

/-! The parent map on the odd lattice. Children are indexed
by the actual cube and no wrapping is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped ENNReal
variable {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C : ℝ}

open Letter.Period.Magnetic.Packing (Grid)
open Critical (mem_box_norm)

def lattice (l : ℕ) : Blocks Site (Grid l) where
  parent := Stress.Fixed.Construction.Mesh.Root.Block.index 0 l
  child i y := Stress.Fixed.Construction.Mesh.Root.Block.width l • y + i.val
  same i y := by
    rw [← Stress.Fixed.Construction.Mesh.Root.Block.mem_tile,Stress.Fixed.Construction.Mesh.Root.Block.tile,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,
      add_sub_cancel_left]
    exact mem_box_norm.mp i.property

theorem children {l : ℕ} (L : Grid l → E →L[ℝ] E) (x : Sheet Site E) (y : Site) :
    (lattice l).advance L x y = ∑ i, L i (x (Stress.Fixed.Construction.Mesh.Root.Block.width l • y + i.val)) :=
  (lattice l).advance_apply L x y


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end

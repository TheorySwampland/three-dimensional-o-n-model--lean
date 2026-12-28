module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Cubes are inclusive integer rectangles. The size bound counts centers,
and the overlap bound counts enlarged cubes near one test cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover

open StatisticalMechanics PhaseDiagram.Pressure
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {x y c : Site} {r s t : ℕ}

def count (M L : ℕ) := (2*((M+2)*L)+1)^3

def bounded (T : Finset Site) (r : ℕ) : Prop :=
  ∀ c : Site, (T.filter fun a => ¬ Disjoint (move c (box r)) (move a (box (2*r)))).card ≤ 343

theorem cube_rect (c : Site) (r : ℕ) : move c (box r) = rect (inflate (c,c) r) := by
  ext x
  have he := mem_move (Λ := box r) c (x-c)
  rw [add_comm c, sub_add_cancel] at he
  rw [he,box_mem_iff,mem_rect]
  simp only [Pi.sub_apply,inflate]
  exact forall_congr' fun _ => by omega

theorem mem_cube : x ∈ move c (box r) ↔ ∀ i, c i - r ≤ x i ∧ x i ≤ c i + r := by
  rw [cube_rect,mem_rect]
  rfl

theorem reverse (hx : x ∈ move c (box r)) : c ∈ move x (box r) := by
  refine mem_cube.mpr fun i => ?_
  have := mem_cube.mp hx i
  omega

theorem add (hx : x ∈ move c (box r)) (hy : y ∈ move x (box s)) (ht : r+s ≤ t) :
    y ∈ move c (box t) := by
  refine mem_cube.mpr fun i => ?_
  have := mem_cube.mp hx i
  have := mem_cube.mp hy i
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover
end

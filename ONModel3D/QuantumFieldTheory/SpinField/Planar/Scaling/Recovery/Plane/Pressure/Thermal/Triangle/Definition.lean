module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Axis

/-! Two copies of an isosceles right triangle of base 2m, joined at the
base and identified along the two legs. Divide each copy at its altitude.
Reflect the second copy across the legs. Each half is now a square of
side m with diagonal sites counted once. The far faces join the squares.
The two near faces of each square join one another, including the loop
at the base corner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open StatisticalMechanics PhaseDiagram
open Seam

def shape (m : ℕ+) : Shape (Fin 2) := fun _ _ => m

abbrev Square (m : ℕ+) := Cell (shape m)
abbrev Point (m L : ℕ+) := ZMod L.val × Square m
abbrev Edge (m L : ℕ+) := SpatialEdge (shape m) L

/-- Address a seam by a tile i and a direction j of two ordinary square
tori. Its two ends are k = 0,1. For i = 0 both ends lie on far faces of
distinct tiles. For i = 1 both ends lie on near faces of the same tile. -/
def piece (i j k : Fin 2) : Fin 2 := if i = 0 then k else j

def normal (i j k : Fin 2) : Fin 2 := if i = 0 then j else k

def depth (m : ℕ+) (i : Fin 2) (d : ℤ) : ℤ :=
  if i = 0 then (m.val:ℤ) - 1 - d else d

def position (m : ℕ+) (i j k : Fin 2) (d v : ℤ) : Square m :=
  Cell.wrap (shape m) (piece i j k) (normal i j k) (depth m i d) v

def ordinary (m L : ℕ+) : Network (Point m L) (Edge m L) :=
  period (· + 1 : ZMod L.val → ZMod L.val) ((Gluing.flat (shape m)).step 0)
    ((Gluing.flat (shape m)).step 1)

variable {m L : ℕ+}

def join (j k : Fin 2) (x : Point m L) : Point m L :=
  (x.1, position m x.2.tile j k 0 (x.2.coord (other j)))

def endpoint (k : Fin 2) (e : Edge m L) : Point m L :=
  if e ∈ vertical (shape m) L then
    Fin.cases e.1 (fun j => join j k e.1) e.2
  else if k = 0 then e.1 else (ordinary m L).stop e

def graph (m L : ℕ+) : Network (Point m L) (Edge m L) := ⟨endpoint 0,endpoint 1⟩

theorem off_cut (e : Edge m L) (he : e ∉ vertical (shape m) L) :
    (graph m L).start e = (ordinary m L).start e ∧
      (graph m L).stop e = (ordinary m L).stop e := by
  simp only [graph,endpoint,ite_eq_right he]
  exact ⟨rfl,rfl⟩

theorem on_cut (x : Point m L) (j : Fin 2) (he : m.val ≤ x.2.coord j + 1) :
    (graph m L).start (x,j.succ) = join j 0 x ∧
      (graph m L).stop (x,j.succ) = join j 1 x := by
  have h : (x,j.succ) ∈ vertical (shape m) L := mem_vertical.mpr ⟨j,rfl,he⟩
  simp only [graph,endpoint,ite_eq_left h]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end

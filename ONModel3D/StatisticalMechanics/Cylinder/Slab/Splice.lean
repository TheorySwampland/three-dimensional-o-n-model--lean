module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Append
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Corridor
import Mathlib.Tactic

/-! The two outer windows run in opposite directions. The intervening
layers are independent reference coordinates before inserting the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Increment (density)

abbrev extent (m n : ℕ) := m+1+(n+m)

def first (m n : ℕ) (w : Path N L (extent m n)) : Path N L m :=
  fun i => w (i.castAdd (n+(m+1)))

def second (m n : ℕ) (w : Path N L (extent m n)) : Path N L m :=
  fun i => w (Fin.natAdd (m+1) (Fin.natAdd n i.rev))

def splice (s t : Path N L m) (z : Fin n → Layer N L) : Path N L (extent m n) :=
  Fin.append (m := m+1) (n := n+(m+1)) s (Fin.append z (fun i => t i.rev))

theorem first_splice (s t : Path N L m) (z : Fin n → Layer N L) :
    first m n (splice s t z) = s :=
  funext fun i => Fin.append_left s _ i

theorem second_splice (s t : Path N L m) (z : Fin n → Layer N L) :
    second m n (splice s t z) = t := by
  funext i
  rw [second,splice, Fin.append_right, Fin.append_right, Fin.rev_rev]

theorem splice_zero (s t : Path N L m) (z : Fin n → Layer N L) :
    splice s t z 0 = s 0 := congrFun (first_splice s t z) 0

theorem splice_last (s t : Path N L m) (z : Fin n → Layer N L) :
    splice s t z (Fin.last (extent m n)) = t 0 := by
  have he := congrFun (second_splice s t z) 0
  simpa only [second, Fin.rev_zero, Fin.natAdd_last, extent] using he

theorem splice_density (β : ℝ) (s t : Path N L m) (z : Fin n → Layer N L) :
    density β (extent m n) (splice s t z) =
      density β m s * (corridor β (s (Fin.last m)) (t (Fin.last m)) z * density β m t) := by
  refine (density_append β s (n := n+m)
    (Fin.append (n := m+1) z (fun i => t i.rev))).trans ?_
  rw [mul_assoc]
  refine congrArg (density β m s * ·) ?_
  refine (tail_density β (s (Fin.last m)) z (m := m) (fun i => t i.rev)).trans ?_
  rw [density_rev]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end

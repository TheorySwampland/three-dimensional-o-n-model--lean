module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Keep every tile on one sheet and glue its positive face to the next tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

variable {N : ℕ+}

def fullShape (W H : ZMod N.val → ℕ+) : Shape (Pillow.Tile N) :=
  fun i => ![W i.1,H i.2]

def tileStep (j : Fin 2) (i : Pillow.Tile N) : Pillow.Tile N :=
  i + ![(1,0),(0,1)] j

def whole (W H : ZMod N.val → ℕ+) : Gluing (fullShape W H) where
  across j := Equiv.addRight (![(1,0),(0,1)] j)
  reflect _ _ := false
  width j i k hk := by
    change fullShape W H (tileStep j i) k = fullShape W H i k
    fin_cases j <;> fin_cases k <;> first | exact (hk rfl).elim | simp [fullShape,tileStep]

def length (W : ZMod N.val → ℕ+) : ℕ+ :=
  ⟨∑ i, (W i).val, Finset.sum_pos (fun i _ => (W i).pos) Finset.univ_nonempty⟩

theorem length_alternate (d a : ℕ+) :
    length (N := Pillow.fourSize) (Pillow.alternate d a) = 2*d+2*a := by
  apply Subtype.ext
  change (∑ i : Pillow.FourIndex, (Pillow.alternate d a i).val) = (2*d+2*a : ℕ+).val
  have hu : (Finset.univ : Finset Pillow.FourIndex) = {0,1,2,3} := by decide
  rw [hu, Finset.sum_insert (by decide : (0 : Pillow.FourIndex) ∉ ({1,2,3} : Finset Pillow.FourIndex)),
    Finset.sum_insert (by decide : (1 : Pillow.FourIndex) ∉ ({2,3} : Finset Pillow.FourIndex)),
    Finset.sum_insert (by decide : (2 : Pillow.FourIndex) ∉ ({3} : Finset Pillow.FourIndex)),
    Finset.sum_singleton, Pillow.alternate_zero, Pillow.alternate_one, Pillow.alternate_two,
    Pillow.alternate_three]
  change d.val + (a.val + (d.val + a.val)) = 2*d.val+2*a.val
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end

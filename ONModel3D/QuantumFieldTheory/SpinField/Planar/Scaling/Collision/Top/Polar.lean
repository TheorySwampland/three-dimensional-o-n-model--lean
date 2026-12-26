module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar.Cube

/-! The marked second difference of kelvin/exclusion.md (7)–(8).
The third difference removes the marked label and the two-cluster
formula fixes the coefficient of the remaining mixed word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open List (replicate)

variable {I : Type} {F : Stable.Data I} {n : List I} {x y z : I} {d : ℕ}

theorem Divides.defect_one (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) (hx : F (replicate (d+1) x) n = 0) (hy : F (replicate (d+1) y) n = 0) :
    2 * marked F n x y z d 1 - marked F n x y z d 0 - marked F n x y z d 2 =
      2 / d * D F n x y d 1 := by
  have hz : D F n x y d 0 = 0 := by simp [D,hy]
  rw [h.replace hs hd,hz,h.formula hs hd hx hy 2 (by omega), Nat.cast_two]
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

theorem Divides.defect (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) (hx : F (replicate (d+1) x) n = 0) (hy : F (replicate (d+1) y) n = 0) :
    2 * marked F n x y z d 1 - marked F n x y z d 0 - marked F n x y z d 2 =
      2 / d * K F n x y d := by
  rw [h.defect_one hs hd hx hy,D_one hs,h.symm hs hd hx hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

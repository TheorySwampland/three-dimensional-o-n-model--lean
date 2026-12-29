module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Position
import Mathlib.Tactic.FinCases

/-! Square coordinates for the two sheets of the triangular graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Scaling.Equator.Loop.Time.Light.Slab

def squareSite (m : ℕ+) (b : Fin 2) (i j : Fin m.val) : Square m where
  tile := b
  coord := ![(i.val : ℤ), (j.val : ℤ)]
  valid k := by
    fin_cases k
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt⟩
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩

theorem squareSite_coord (m : ℕ+) (b : Fin 2) (i j : Fin m.val) (k : Fin 2) :
    (squareSite m b i j).coord k = if k = 0 then (i.val : ℤ) else j.val := by
  fin_cases k <;> rfl

def squareEquiv (m : ℕ+) : (Fin 2 × Fin m.val × Fin m.val) ≃ Square m where
  toFun x := squareSite m x.1 x.2.1 x.2.2
  invFun x :=
    (x.tile, ⟨(x.coord 0).toNat, Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (x.valid 0).1]
      exact (x.valid 0).2)⟩,
      ⟨(x.coord 1).toNat, Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (x.valid 1).1]
        exact (x.valid 1).2)⟩)
  left_inv := by
    rintro ⟨b,i,j⟩
    rfl
  right_inv x := by
    refine Cell.ext rfl fun k => ?_
    fin_cases k
    · exact Int.toNat_of_nonneg (x.valid 0).1
    exact Int.toNat_of_nonneg (x.valid 1).1

/-- Split the graph spin table into its two spatial sheets, with a time
column at every spatial coordinate. -/
def spinEquiv (m L : ℕ+) (n : ℕ) :
    (Point m L → Angular.Bits n) ≃ (Field m (Column L n) × Field m (Column L n)) where
  toFun s := (fun i j t => s (t,squareSite m 0 i j), fun i j t => s (t,squareSite m 1 i j))
  invFun q z :=
    let p := (squareEquiv m).symm z.2
    (if p.1 = 0 then q.1 else q.2) p.2.1 p.2.2 z.1
  left_inv := by
    intro s
    funext ⟨t,z⟩
    obtain ⟨⟨b,i,j⟩,rfl⟩ := (squareEquiv m).surjective z
    simp only [Equiv.symm_apply_apply]
    fin_cases b <;> rfl
  right_inv := by
    intro q
    apply Prod.ext <;> funext i j t
    · change (if ((squareEquiv m).symm ((squareEquiv m) (0,i,j))).1 = 0 then q.1 else q.2)
        _ _ _ = _
      rw [(squareEquiv m).symm_apply_apply]
      rfl
    · change (if ((squareEquiv m).symm ((squareEquiv m) (1,i,j))).1 = 0 then q.1 else q.2)
        _ _ _ = _
      rw [(squareEquiv m).symm_apply_apply]
      rfl

theorem position_wall (m : ℕ+) (b j k : Fin 2) (v : Fin m.val) :
    let w : Fin m.val := if b = 0 then deep m else 0
    let a := normal b j k
    position m b j k 0 v.val =
      squareSite m (piece b j k) (if a = 0 then w else v) (if a = 0 then v else w) := by
  let w : Fin m.val := if b = 0 then deep m else 0
  let a := normal b j k
  have h0 : Valid m 0 := ⟨le_rfl, Int.ofNat_lt.mpr m.pos⟩
  have hv : Valid m v.val := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr v.isLt⟩
  have hw : depth m b 0 = (w.val : ℤ) := by
    by_cases hb : b = 0
    · simp only [depth, w, deep, ite_eq_left hb, sub_zero]
      have := m.pos
      omega
    simp only [depth, w, ite_eq_right hb, Fin.val_zero, Nat.cast_zero]
  refine Cell.ext_axis a rfl ?_ ?_
  · rw [position_normal m b j k _ h0, hw, squareSite_coord]
    simp only [a]
    rcases either_axis 0 (normal b j k) with ha|ha <;> simp [ha, other, w]
  · rw [position_tangent m b j k 0 hv, squareSite_coord]
    simp only [a]
    rcases either_axis 0 (normal b j k) with ha|ha <;> simp [ha, other]

private theorem val_add_one (m : ℕ+) {i : Fin m.val} (h : i.val+1 < m.val) :
    (i+1).val = i.val+1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m.val), Nat.mod_eq_of_lt h]

theorem squareSite_step₀ (m : ℕ+) (b : Fin 2) (i j : Fin m.val)
    (hi : i.val+1 < m.val) :
    (Gluing.flat (shape m)).step 0 (squareSite m b i j) = squareSite m b (i+1) j := by
  have h : (squareSite m b i j).coord 0 + 1 < (shape m b 0).val := by
    change (i.val : ℤ) + 1 < m.val
    exact_mod_cast hi
  obtain ⟨ht,hc⟩ := (Gluing.flat (shape m)).step_inner h
  refine Cell.ext_axis 0 ht ?_ ?_
  · rw [hc, Function.update_self]
    change (i.val : ℤ) + 1 = ((i+1).val : ℤ)
    rw [val_add_one m hi, Nat.cast_add, Nat.cast_one]
  rw [hc, Function.update_of_ne (other_ne 0)]
  rfl

theorem squareSite_step₁ (m : ℕ+) (b : Fin 2) (i j : Fin m.val)
    (hj : j.val+1 < m.val) :
    (Gluing.flat (shape m)).step 1 (squareSite m b i j) = squareSite m b i (j+1) := by
  have h : (squareSite m b i j).coord 1 + 1 < (shape m b 1).val := by
    change (j.val : ℤ) + 1 < m.val
    exact_mod_cast hj
  obtain ⟨ht,hc⟩ := (Gluing.flat (shape m)).step_inner h
  refine Cell.ext_axis 1 ht ?_ ?_
  · rw [hc, Function.update_self]
    change (j.val : ℤ) + 1 = ((j+1).val : ℤ)
    rw [val_add_one m hj, Nat.cast_add, Nat.cast_one]
  rw [hc, Function.update_of_ne (other_ne 1)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end

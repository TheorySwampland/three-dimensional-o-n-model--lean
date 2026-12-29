module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow.Basic
import Mathlib.Tactic.Ring

/-! The alternating four-by-four tiling gives four disjoint rectangles
and their perforated complement, each doubled along its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Pillow

theorem card_shape {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) :
    Fintype.card (Cell (shape W H keep)) =
      2 * ∑ x ∈ keep, (W x.1).val * (H x.2).val := by
  have hcard (x : ↥keep × Bool) : Fintype.card (Sheet (shape W H keep) x) =
      (W x.1.val.1).val * (H x.1.val.2).val := by
    change Fintype.card (ZMod (W x.1.val.1).val × ZMod (H x.1.val.2).val) = _
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  rw [← Fintype.card_congr (sheetEquiv (shape W H keep)), Fintype.card_sigma]
  simp_rw [hcard, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
  exact congrArg ((2:ℕ) * ·) (Finset.sum_coe_sort keep (fun x => (W x.1).val * (H x.2).val))

abbrev fourSize : ℕ+ := ⟨4,by decide⟩

abbrev FourIndex := ZMod fourSize.val

def four : Finset (Tile fourSize) :=
  ({0,2} : Finset FourIndex) ×ˢ ({0,2} : Finset FourIndex)

def alternate (d a : ℕ+) (i : FourIndex) : ℕ+ :=
  if i = 0 ∨ i = 2 then d else a

@[simp] theorem alternate_zero (d a : ℕ+) : alternate d a 0 = d :=
  ite_eq_left (Or.inl rfl)

@[simp] theorem alternate_one (d a : ℕ+) : alternate d a 1 = a :=
  ite_eq_right (by decide)

@[simp] theorem alternate_two (d a : ℕ+) : alternate d a 2 = d :=
  ite_eq_left (Or.inr rfl)

@[simp] theorem alternate_three (d a : ℕ+) : alternate d a 3 = a :=
  ite_eq_right (by decide)

private theorem axis_inside (d a : ℕ+) :
    (∑ i ∈ ({0,2} : Finset (FourIndex)), (alternate d a i).val) = 2*d.val := by
  rw [Finset.sum_insert (by decide : (0 : FourIndex) ∉ ({2} : Finset (FourIndex))),
    Finset.sum_singleton, alternate_zero, alternate_two, two_mul]

private theorem axis_all (d a : ℕ+) :
    (∑ i : FourIndex, (alternate d a i).val) = 2*d.val + 2*a.val := by
  have hu : (Finset.univ : Finset (FourIndex)) = {0,1,2,3} := by decide
  rw [hu, Finset.sum_insert (by decide : (0 : FourIndex) ∉ ({1,2,3} : Finset (FourIndex))),
    Finset.sum_insert (by decide : (1 : FourIndex) ∉ ({2,3} : Finset (FourIndex))),
    Finset.sum_insert (by decide : (2 : FourIndex) ∉ ({3} : Finset (FourIndex))),
    Finset.sum_singleton, alternate_zero, alternate_one, alternate_two, alternate_three]
  ring

private theorem inside_sum (d a u v : ℕ+) :
    (∑ x ∈ four, (alternate d a x.1).val * (alternate u v x.2).val) =
      (2*d.val)*(2*u.val) := by
  rw [four, Finset.sum_product' ({0,2} : Finset FourIndex) ({0,2} : Finset FourIndex)
    (fun x y => (alternate d a x).val * (alternate u v y).val)]
  simp_rw [← Finset.mul_sum, axis_inside]
  rw [← Finset.sum_mul, axis_inside]

private theorem all_sum (d a u v : ℕ+) :
    (∑ x : Tile fourSize, (alternate d a x.1).val * (alternate u v x.2).val) =
      (2*d.val+2*a.val)*(2*u.val+2*v.val) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, axis_all]
  rw [← Finset.sum_mul, axis_all]

theorem card_inside (d a u v : ℕ+) :
    Fintype.card (Cell (shape (alternate d a) (alternate u v) four)) = 8*d.val*u.val := by
  rw [card_shape (N := fourSize), inside_sum]
  ring

theorem card_outside (d a u v : ℕ+) :
    Fintype.card (Cell (shape (alternate d a) (alternate u v) fourᶜ)) =
      2*(2*d.val+2*a.val)*(2*u.val+2*v.val) - 8*d.val*u.val := by
  rw [card_shape (N := fourSize)]
  change 2 * (∑ x ∈ Finset.univ \ four, (alternate d a x.1).val * (alternate u v x.2).val) = _
  have hs := Finset.sum_sdiff (f := fun x : Tile fourSize =>
    (alternate d a x.1).val * (alternate u v x.2).val) (Finset.subset_univ four)
  rw [Nat.eq_sub_of_add_eq hs, Nat.mul_sub_left_distrib, all_sum, inside_sum]
  congr 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Pillow
end

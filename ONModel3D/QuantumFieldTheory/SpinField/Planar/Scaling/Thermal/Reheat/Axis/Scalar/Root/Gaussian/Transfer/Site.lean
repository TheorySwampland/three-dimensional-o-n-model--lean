module

public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.StatisticalMechanics.Lateral.Average

/-! A finite box of prescribed radius has a unique lattice center.
The center follows the box under translation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

def Box (r : ℕ) (C : Finset Site) : Prop :=
  ∃ x : Site, C = move x (box r)

noncomputable def center (r : ℕ) (C : Finset Site) : Site := by
  classical
  exact if h : Box r C then Classical.choose h else 0

private theorem coordinate_le_of_subset {r : ℕ} {x y : Site}
    (h : move x (box r) ⊆ move y (box r)) (i : Fin 3) : x i ≤ y i := by
  let u : Site := fun _ => (r : ℤ)
  have hu : u ∈ box r := (Pressure.box_mem_iff _ _).mpr
    (fun j => ⟨neg_le_self (Nat.cast_nonneg r),le_rfl⟩)
  have hs : x + u ∈ move y (box r) := h ((mem_move x u).mpr hu)
  have ht : x + u - y ∈ box r := (mem_move y (x + u - y)).mp (by
    rwa [add_comm y,sub_add_cancel])
  have hb := ((Pressure.box_mem_iff _ _).mp ht i).2
  change x i + (r : ℤ) - y i ≤ (r : ℤ) at hb
  omega

private theorem center_unique {r : ℕ} {x y : Site}
    (h : move x (box r) = move y (box r)) : x = y :=
  funext fun i => le_antisymm (coordinate_le_of_subset h.le i) (coordinate_le_of_subset h.ge i)

theorem center_box (r : ℕ) (x : Site) : center r (move x (box r)) = x := by
  classical
  have h : Box r (move x (box r)) := ⟨x,rfl⟩
  unfold center
  rw [dite_eq_left h]
  exact center_unique (Classical.choose_spec h).symm

theorem box_move (r : ℕ) (x : Site) (C : Finset Site) : Box r (move x C) ↔ Box r C := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨-x+y,?_⟩
    apply Finset.map_injective (Equiv.addLeft x).toEmbedding
    change move x C = move x (move (-x+y) (box r))
    rwa [Lateral.move_move,add_neg_cancel_left]
  · rintro ⟨y,rfl⟩
    exact ⟨x+y,Lateral.move_move x y _⟩

theorem center_move {r : ℕ} {C : Finset Site} (h : Box r C) (x : Site) :
    center r (move x C) = x + center r C := by
  obtain ⟨y,rfl⟩ := h
  rw [Lateral.move_move,center_box,center_box]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

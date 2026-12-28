module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# A translated grid with a fixed set of colors

The lower corner of the parent box is the origin of the grid.
The final partial cells are kept. This ensures that all child
centers are still in the parent box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
open NonGaussian.Encounter (cube child mem_cube exists_child)

variable {k : ℕ}

theorem inside : x ∈ move o (box n) ↔
    ∀ j, o j - n ≤ x j ∧ x j ≤ o j + (n:ℤ) := by
  have h := mem_move (Λ := box n) o (x-o)
  rw [add_sub_cancel,Pressure.box_mem_iff] at h
  rw [h]
  exact forall_congr' fun j => by rw [Pi.sub_apply]; omega

theorem cardinal (o : Site) (n : ℕ) :
    ((move o (box n)).card : ℝ) = (2*(n:ℝ)+1)^3 := by
  rw [move,Finset.card_map,Pressure.box_card]
  push_cast
  rfl

theorem contents (hy : y ∈ move o (box n)) (h : n + m ≤ k) :
    move y (box m) ⊆ move o (box k) := by
  intro x hx
  refine inside.mpr fun j => ?_
  have := inside.mp hy j
  have := inside.mp hx j
  omega

abbrev Index (n m : ℕ) := Fin 3 → Fin (2*n/m+1)

abbrev Color := Fin 3 → Fin 257

def bottom (o : Site) (n : ℕ) : Site := fun j => o j - n

def center (o : Site) (i : Index n m) := child (bottom o n) m i

def color (i : Index n m) : Color := fun j => ⟨(i j).val % 257,Nat.mod_lt _ (by decide)⟩

theorem center_mem (hm : 1 ≤ m) (o : Site) (i : Index n m) :
    center o i ∈ move o (box n) := by
  refine inside.mpr fun j => ?_
  have ht := (Nat.le_div_iff_mul_le hm).mp (show (i j).val ≤ 2*n/m by exact Nat.le_of_lt_succ (i j).isLt)
  simp only [center,child,bottom]
  omega

theorem cover (hm : 1 ≤ m) (hx : x ∈ move o (box n)) :
    ∃ i : Index n m, x ∈ move (center o i) (box m) := by
  have h₁ : 2*n < (2*n/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (2*n/m))
  have h₂ : x ∈ cube (bottom o n) ((2*n/m+1)*m) := by
    refine mem_cube.mpr fun j => ?_
    have := inside.mp hx j
    unfold bottom
    omega
  obtain ⟨i,hi⟩ := exists_child hm h₂
  refine ⟨i,inside.mpr fun j => ?_⟩
  change _ ≤ x j ∧ x j ≤ child (bottom o n) m i j + (m:ℤ)
  unfold center
  have := mem_cube.mp hi j
  omega

theorem disjoint (hm : 1 ≤ m) {i j : Index n m} (hij : i ≠ j) (hc : color i = color j) :
    Disjoint (move (center o i) (box (128*m))) (move (center o j) (box (128*m))) := by
  refine Finset.disjoint_left.mpr fun x hi hj => hij ?_
  funext a
  have h₁ := inside.mp hi a
  have h₂ := inside.mp hj a
  simp only [center,child,bottom] at h₁ h₂
  have he : (i a).val % 257 = (j a).val % 257 := congrArg Fin.val (congrFun hc a)
  apply Fin.ext
  by_contra h
  have hd : (i a).val + 257 ≤ (j a).val ∨ (j a).val + 257 ≤ (i a).val := by omega
  rcases hd with hd|hd
  · have := Nat.mul_le_mul_right m hd
    rw [Nat.add_mul] at this
    omega
  · have := Nat.mul_le_mul_right m hd
    rw [Nat.add_mul] at this
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end

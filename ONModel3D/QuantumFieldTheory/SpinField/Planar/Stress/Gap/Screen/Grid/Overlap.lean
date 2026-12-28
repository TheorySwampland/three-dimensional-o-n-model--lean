module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Label

/-! # Bounded overlap of the magnetic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

variable {A : Finset Site} {Ω : Finset Site} {a : Fin 3}

def overlap : ℝ := ((box 19).card : ℝ)

theorem overlap_nonneg : 0 ≤ overlap := Nat.cast_nonneg _

theorem block_neighbors (hr : 0 < r) (x : Site) :
    (A.filter (fun j => x ∈ move (center r j) (box (18*r)))) ⊆
      move (tile r x) (box 19) := by
  intro j hj
  have h₁ := mem_move_box.mp (Finset.mem_filter.mp hj).2
  rw [dist_comm, Nat.cast_mul, Nat.cast_ofNat] at h₁
  have h₂ := mem_move_box.mp (tile_mem hr x)
  have h₃ := dist_triangle (center r j) x (center r (tile r x))
  rw [dist_center] at h₃
  rw [mem_move_box, Nat.cast_ofNat]
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mp
  linarith

def amount (R L r : ℕ) (Ω : Finset Site) (U : ↥Ω → ℝ) (j : Site) : ℝ :=
  ∑ i ∈ region Ω (zone R L), if i.val ∈ move (center r j) (box (18*r)) then U i else 0

theorem amount_nonneg {U : ↥Ω → ℝ} (hu : ∀ i, 0 ≤ U i) (R L r : ℕ) (j : Site) :
    0 ≤ amount R L r Ω U j :=
  Finset.sum_nonneg fun i _ => ite_nonneg (hu i) le_rfl

theorem delta_ball (h : Scale r L R) (hd : delta R L r S a j ≠ 0) :
    move (center r j) (box (18*r)) ⊆ zone R L := by
  have hs := h.small
  intro x hx
  exact delta_zone h hd (mem_move_box.mpr ((mem_move_box.mp hx).trans
    (Nat.cast_le.mpr (by omega))))

theorem amount_eq (h : Scale r L R) (hd : delta R L r S a j ≠ 0) (U : ↥Ω → ℝ) :
    amount R L r Ω U j =
      ∑ i ∈ region Ω (move (center r j) (box (18*r))), U i := by
  rw [amount, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, mem_region]
  exact ⟨And.right, fun hi => ⟨delta_ball h hd hi, hi⟩⟩

theorem amount_sum (hr : 0 < r) {U : ↥Ω → ℝ} (hu : ∀ i, 0 ≤ U i)
    (A : Finset Site) (R L : ℕ) :
    ∑ j ∈ A, amount R L r Ω U j ≤ overlap * ∑ i ∈ region Ω (zone R L), U i := by
  unfold amount
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hu i)
  have hh := Finset.card_le_card (block_neighbors (A := A) hr i.val)
  rw [move, Finset.card_map] at hh
  exact Nat.cast_le.mpr hh

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end

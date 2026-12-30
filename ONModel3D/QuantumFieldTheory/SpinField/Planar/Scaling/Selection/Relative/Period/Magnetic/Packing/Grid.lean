module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Subset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The punctured cube estimate on the actual odd grid. Its
constant does not depend on the width, even when the active sites
occupy only part of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open Finset Critical MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open scoped ENNReal

abbrev Grid (m : ℕ) := ↥(box m)

def gap (m : ℕ) (x y : Grid m) := ‖x.val - y.val‖ / (width m : ℝ)

private theorem count (m : ℕ) : Fintype.card (Grid m) = (width m)^3 := by
  exact (Fintype.card_coe (box m)).trans (card_box m)

private theorem in_box {x : Site} {t : ℝ} (ht : 0 ≤ t) (hx : ‖x‖ ≤ t) :
    x ∈ box ⌊t⌋₊ := by
  rw [mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have hi := (norm_le_pi_norm x i).trans hx
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,
    Nat.cast_le,Nat.le_floor_iff ht]
  simpa only [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] using hi

theorem grid_cubic (m : ℕ) : Cubic (uniform (Grid m)) (gap m) 27 := by
  intro y t ht
  let S := univ.filter fun x => 0 < gap m x y ∧ gap m x y ≤ t
  have he : {x | 0 < gap m x y ∧ gap m x y ≤ t} = (S : Set (Grid m)) := by
    ext x
    simp [S]
  rw [he,uniform_finset,count,Nat.cast_pow]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  let r := t * width m
  have hr : 0 ≤ r := (mul_pos ht hb).le
  have hi (x : Grid m) (hx : x ∈ S) : x.val-y.val ∈ box ⌊r⌋₊ :=
    in_box hr ((div_le_iff₀ hb).mp (mem_filter.mp hx).2.2)
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero,zero_div]
    positivity
  have hl : 0 < (⌊r⌋₊:ℝ) := by
    have hp := (lt_div_iff₀ hb).mp (show 0 < ‖x.val-y.val‖/(width m:ℝ) from
      (mem_filter.mp hx).2.1)
    rw [zero_mul] at hp
    exact hp.trans_le (mem_box_norm.mp (hi x hx))
  have h1 : 1 ≤ (⌊r⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊r⌋₊ from Nat.cast_pos.mp hl)
  have hc : S.card ≤ (box ⌊r⌋₊).card :=
    card_le_card_of_injOn (fun x => x.val-y.val) hi
      (fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h))
  rw [card_box] at hc
  rw [div_le_iff₀ (by positivity : 0 < (width m:ℝ)^3)]
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  have h₀ : 2 * (⌊r⌋₊:ℝ) + 1 ≤ 3*r := by linarith only [h1,Nat.floor_le hr]
  exact (pow_le_pow_left₀ (by positivity) h₀ 3).trans_eq (by unfold r; ring)

theorem grid_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) (hu : 2*α < 3)
    {d : Finset (Grid m) → Grid m → ℝ}
    (hd : ∀ s i, i ∈ s → 0 ≤ d s i ∧
      (1 ≤ d s i ∨ ∃ j ∈ s, j ≠ i ∧ d s i = gap m i j))
    (A : Finset (Grid m)) (k : ℕ) :
    (∑ s ∈ A.powersetCard k, (((width m:ℝ)^3)⁻¹)^k * ∏ i ∈ s, (d s i)^(-α)) ≤
      rate 27 α ^ k * (k.factorial:ℝ)^(α/3-1) := by
  let _ : Nonempty (Grid m) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  simpa only [count,Nat.cast_pow] using subsets (grid_cubic m) (by norm_num) hα hu hd A k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end

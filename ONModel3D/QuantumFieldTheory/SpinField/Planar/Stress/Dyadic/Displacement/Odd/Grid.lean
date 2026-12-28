module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-!
# A symmetric three-dimensional sparse array
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def width (d : ℕ) : ℕ := 64 * (2*d+1)
def count (d : ℕ) : ℝ := (box d).card
def cell (r : ℕ) (u : Site) : Site := (64*r) • u
def reach (d r : ℕ) : ℕ := (64*r)*d

theorem width_ge (d : ℕ) : 2 ≤ width d := by unfold width; omega
theorem count_eq (d : ℕ) : count d = (2*(d:ℝ)+1)^3 := by
  rw [count, box_card]
  push_cast
  rfl


theorem count_one (d : ℕ) : 1 ≤ count d :=
  by
    unfold count
    exact_mod_cast (Finset.card_pos.mpr ⟨0, origin_mem d⟩)

theorem count_pos (d : ℕ) : 0 < count d := zero_lt_one.trans_le (count_one d)

theorem radius_bound (d r : ℕ) : r + reach d r ≤ width d * r := by
  unfold reach width
  nlinarith [Nat.zero_le (r*d)]

theorem reach_le (d r : ℕ) : reach d r ≤ width d * r :=
  (Nat.le_add_left ..).trans (radius_bound d r)

variable {d : ℕ} {u v : Site}

theorem cell_inside (r : ℕ) (hu : u ∈ box d) : cell r u ∈ box (reach d r) := by
  rw [mem_box_norm, reach, Nat.cast_mul]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
    (mem_box_norm.mp hu) (Nat.cast_nonneg _))

theorem cell_mem (r : ℕ) (hu : u ∈ box d) : cell r u ∈ box (width d * r) :=
  Cut.box_subset (reach_le d r) (cell_inside r hu)

theorem cell_separated (hr : 0 < r) (h : u ≠ v) :
    16 * ((2*r : ℕ) : ℝ) < dist (cell r u) (cell r v) := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! he
    exact h (funext he)
  have hn : 1 ≤ ‖u-v‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [Pi.sub_apply, Int.norm_eq_abs]
    have hi' : (1 : ℤ) ≤ |u i - v i| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hi)
      omega
    exact_mod_cast hi'
  rw [cell, cell, contactTile_dist (by omega : 0 < 64*r)]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hn)
  exact_mod_cast (by omega : 16*(2*r) < 64*r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end

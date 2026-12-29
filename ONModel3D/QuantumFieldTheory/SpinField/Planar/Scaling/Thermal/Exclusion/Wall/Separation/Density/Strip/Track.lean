module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Different slots occupy separate residue classes. The two
fixed heights both belong to the unused residue class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Real (smoothTransition)
open Filter
open scoped Topology

variable {m : ℕ}

def period (m : ℕ) : ℕ := 3 * (m + 1)

theorem period_pos (m : ℕ) : 0 < period m := by unfold period; omega

def phase (i : Fin m) : ℝ := 3 * ((i.val:ℝ)+1)

def track (i : Fin m) (n j : ℕ) : ℤ :=
  (i.val:ℤ) + 1 + ((m:ℤ)+1) * ((reach n:ℤ)-j)

theorem track_ne (i : Fin m) (n j : ℕ) (u : ℤ) :
    track i n j ≠ ((m:ℤ)+1)*u := by
  intro he
  have ht : (i.val:ℤ)+1 = ((m:ℤ)+1)*(u-((reach n:ℤ)-j)) := by
    rw [mul_sub]
    exact eq_sub_of_add_eq he
  rcases le_or_gt (u-((reach n:ℤ)-j)) 0 with hu | hu
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0:ℤ) ≤ m+1) hu
    omega
  have := le_mul_of_one_le_right (by omega : (0:ℤ) ≤ m+1)
    (show 1 ≤ u-((reach n:ℤ)-j) by omega)
  omega

theorem track_apart {i i' : Fin m} (h : i ≠ i') (n j j' : ℕ) :
    track i n j ≠ track i' n j' := by
  intro he
  have ht : (i.val:ℤ)-i'.val = ((m:ℤ)+1)*((j:ℤ)-j') := by
    unfold track at he
    linarith only [he]
  have hn : (i.val:ℤ) ≠ i'.val := fun hu => h (Fin.ext (by exact_mod_cast hu))
  rcases lt_trichotomy ((j:ℤ)-j') 0 with hu | hu | hu
  · have := mul_le_mul_of_nonneg_left (show (j:ℤ)-j' ≤ -1 by omega)
      (by omega : (0:ℤ) ≤ m+1)
    rw [mul_neg_one] at this
    omega
  · rw [hu,mul_zero] at ht
    omega
  have := le_mul_of_one_le_right (by omega : (0:ℤ) ≤ m+1)
    (show 1 ≤ (j:ℤ)-j' by omega)
  omega

theorem track_eq (i : Fin m) (n j : ℕ) :
    3 * (track i n j:ℝ) = phase i - period m * ((j:ℝ) - reach n) := by
  unfold phase period track
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end

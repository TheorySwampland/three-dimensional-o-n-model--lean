module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local estimate may choose a different increasing charge on
each radius window. The windows can be collected before integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Filter MeasureTheory Real Set
open Latitude (widths)
open scoped Topology

variable {w ε δ K a : ℝ} {f g : ℝ → ℝ}

def Paid (w ε δ K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc (49/100:ℝ) (52/100), ∃ g : ℝ → ℝ, Monotone g ∧ (∀ r, g r ∈ Icc (0:ℝ) K) ∧
    ∀ᵐ r : ℝ, r ∈ Icc a (a+w) → r ∈ widths → |f r| ≤ ε + (g (r+δ)-g r)

def left (w : ℝ) (i : ℕ) := 49/100 + (i:ℝ)*w
def count (w : ℝ) := ⌊1/w⌋₊ + 1

theorem count_le (hw : 0 < w) (hw' : w ≤ 1) : (count w:ℝ) ≤ 2/w := by
  rw [count,Nat.cast_add,Nat.cast_one]
  linarith only [show 2/w = 1/w + 1/w by ring,Nat.floor_le (show 0 ≤ 1/w by positivity), (one_le_div hw).mpr hw']

theorem cover (hw : 0 < w) {r : ℝ} (hr : r ∈ widths) :
    ∃ i ∈ Finset.range (count w), left w i ∈ Icc (49/100:ℝ) (52/100) ∧
      r ∈ Icc (left w i) (left w i+w) := by
  let u := (r-49/100)/w
  have h₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr.1.le) hw.le
  have h₁ : u ≤ 1/w := div_le_div_of_nonneg_right (by linarith only [hr.2]) hw.le
  have h₂ := (le_div_iff₀ hw).mp (Nat.floor_le h₀)
  have h₃ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one u)
  refine ⟨⌊u⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono h₁)),?_,?_⟩
  · exact ⟨le_add_of_nonneg_right (by positivity),by unfold left; linarith only [h₂,hr.2]⟩
  constructor <;> unfold left <;> linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

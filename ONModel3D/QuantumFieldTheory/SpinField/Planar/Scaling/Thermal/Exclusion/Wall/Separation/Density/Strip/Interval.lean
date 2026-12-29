module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each time window lies in a closed interval. Intervals assigned
to different slots are disjoint and avoid the two given heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Real (smoothTransition)
open Filter
open scoped Topology

variable {m : ℕ} {a w q t : ℝ} {z z' : ℤ}

def start (a q : ℝ) (z : ℤ) : ℝ := a + (3 * (z:ℝ) - 1)/q

def stop (a q : ℝ) (z : ℤ) : ℝ := a + (3 * (z:ℝ) + 1)/q

def interval (a q : ℝ) (z : ℤ) : Set ℝ := Set.Icc (start a q z) (stop a q z)

theorem mem_interval (hq : 0 < q) :
    t ∈ interval a q z ↔ -1 ≤ q*(t-a)-3*z ∧ q*(t-a)-3*z ≤ 1 := by
  rw [interval,Set.mem_Icc,start,stop,← le_sub_iff_add_le',← sub_le_iff_le_add',
    div_le_iff₀ hq,le_div_iff₀ hq]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem intervals (a : ℝ) (hq : 0 < q) (hz : z ≠ z') :
    Disjoint (interval a q z) (interval a q z') := by
  refine Set.disjoint_left.mpr fun t ht ht' => ?_
  obtain ⟨h₁,h₂⟩ := (mem_interval hq).mp ht
  obtain ⟨h₃,h₄⟩ := (mem_interval hq).mp ht'
  rcases lt_or_gt_of_ne hz with h | h
  · have hi : (z:ℝ)+1 ≤ z' := by exact_mod_cast (show z+1 ≤ z' by omega)
    linarith only [hi,h₂,h₃]
  have hi : (z':ℝ)+1 ≤ z := by exact_mod_cast (show z'+1 ≤ z by omega)
  linarith only [hi,h₁,h₄]

theorem avoids (a : ℝ) (hw : 0 < w) (i : Fin m) (n j : ℕ) :
    a ∉ interval a (speed (period m) w n) (track i n j) ∧
    a+w ∉ interval a (speed (period m) w n) (track i n j) := by
  have hs := speed_pos (period_pos m) hw n
  constructor
  · intro ht
    apply Set.disjoint_left.mp (intervals a hs (track_ne i n j 0)) ht
    rw [mem_interval hs]
    simp
  intro ht
  apply Set.disjoint_left.mp (intervals a hs (track_ne i n j ((n:ℤ)+1))) ht
  rw [mem_interval hs,add_sub_cancel_left,speed,div_mul_cancel₀ _ hw.ne',period]
  push_cast
  constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end

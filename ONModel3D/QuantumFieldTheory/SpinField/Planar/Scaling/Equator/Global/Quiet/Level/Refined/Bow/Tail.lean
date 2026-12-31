module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Retain the whole weighted hinge correction until after
summing over depths. Its bound need only be uniform in latitude
for the sum, even when individual terms are not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Finset

def carry (f : ℕ → ℝ) (k j : ℕ) :=
  ((∑ i ∈ range k, 2^i*f i) - ∑ i ∈ range j, 2^i*f i)/(2:ℝ)^j

theorem carry_next (f : ℕ → ℝ) (k j : ℕ) :
    carry f k j = f j + 2*carry f k (j+1) := by
  unfold carry
  rw [sum_range_succ,pow_succ]
  field_simp
  ring

def revised (F : Readout) (h : ℝ) (k j : ℕ) (z : ℝ × ℝ) :=
  straightAt F h j z + carry (fun i => hinge F h i z) k j

def total (F : Readout) (h : ℝ) (k : ℕ) (z : ℝ × ℝ) :=
  ∑ i ∈ range k, 2^i * hinge F h i z

theorem at_zero (F : Readout) (h : ℝ) (k : ℕ) (z : ℝ × ℝ) :
    revised F h k 0 z = straightAt F h 0 z + total F h k z := by
  simp [revised,carry,total]

theorem at_last (F : Readout) (h : ℝ) (k : ℕ) (z : ℝ × ℝ) :
    revised F h k k z = straightAt F h k z := by
  simp [revised,carry]

theorem adjusted {F : Readout} {h : ℝ} {j : ℕ}
    (he : Same (fun z => straightAt F h j z - 2*straightAt F h (j+1) z)
      (fun z => link F h j z - hinge F h j z)) (k : ℕ) :
    Same (fun z => revised F h k j z - 2*revised F h k (j+1) z) (link F h j) := by
  intro θ ht
  filter_upwards [he θ ht] with r hh hr
  rw [revised,revised,carry_next _ k j]
  rw [show ∀ a b c d : ℝ, a+(b+2*c)-2*(d+c) = (a-2*d)+b by intros; ring]
  rw [hh hr,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end

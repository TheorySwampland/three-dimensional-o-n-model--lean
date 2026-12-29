module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Reach.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Local colour pattern of the test in a horizontal strip -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump
open Arm.Slot (charge)
open Reach

variable {S : Finset Sweep.Site → ℝ} {b w l m h K : ℝ}

open Grid

def row (m a b : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re < m ∧ a < z.im ∧ z.im < b}

theorem window_row (m a b : ℝ) : Sweep.Window (row m a b) := by
  refine ⟨(measurableSet_le measurable_const Complex.measurable_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
       (isOpen_lt Complex.continuous_im continuous_const).measurableSet)),
    (window_block (2*(max (-a) b+1)) 0 m).bounded.subset ?_⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁,h₂,abs_lt.mpr ⟨by linarith only [h₃,le_max_left (-a) b],
    by linarith only [h₄,le_max_right (-a) b]⟩⟩

def colour (low high : Prop) (i j : ℤ) : Prop :=
  (i = -1 ∧ (j = -1 → low) ∧ (j = 1 → high)) ∨ (i = 0 ∧ j = -1 ∧ low)

theorem blank (p q : Prop) : ¬ colour p q 0 0 := by simp [colour]

private theorem choose {x : ℝ} (f : ℤ → Prop) (hx : |x| < 3*m/2)
    (ha : x ≠ -(m/2)) (hb : x ≠ m/2) :
    line m f x ↔ if x < -(m/2) then f (-1) else if x < m/2 then f 0 else f 1 := by
  obtain ⟨hu,hv⟩ := abs_lt.mp hx
  constructor
  · intro h
    split_ifs with h₁ h₂
    · apply h (-1) (by decide) (by decide)
      push_cast
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · apply h 0 (by decide) (by decide)
      push_cast
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    apply h 1 (by decide) (by decide)
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro h i hi hi' hm
  obtain ⟨hl,hr⟩ := abs_le.mp hm
  have hd : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases hd with rfl|rfl|rfl
  · push_cast at hl hr
    rwa [ite_eq_left (show x < -(m/2) from lt_of_le_of_ne (by linarith) ha)] at h
  · push_cast at hl hr
    rwa [ite_eq_right (show ¬ x < -(m/2) by linarith), ite_eq_left (show x < m/2 from lt_of_le_of_ne (by linarith) hb)] at h
  push_cast at hl hr
  rwa [ite_eq_right (show ¬ x < -(m/2) by linarith), ite_eq_right (show ¬ x < m/2 by linarith)] at h

theorem mask {z : ℂ} {low high : Prop}
    (hz : z ∈ center (3*m) (3*h))
    (h₁ : z.re ≠ -(m/2)) (h₂ : z.re ≠ m/2)
    (h₃ : z.im ≠ -(h/2)) (h₄ : z.im ≠ h/2) :
    z ∈ cells m h (colour low high) ↔
      (z.re < -(m/2) ∧ (low ∨ -(h/2) < z.im) ∧ (high ∨ z.im < h/2)) ∨
      (|z.re| < m/2 ∧ z.im < -(h/2) ∧ low) := by
  obtain ⟨hx,hy⟩ := hz
  change _ ∧ _ ∧ line m (fun i => line h (colour low high i) z.im) z.re ↔ _
  have he (i : ℤ) := choose (colour low high i) hy h₃ h₄
  rw [and_iff_right hx,and_iff_right hy,choose _ hx h₁ h₂]
  simp only [he,abs_lt]
  split_ifs <;> norm_num [colour] <;> grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short
end

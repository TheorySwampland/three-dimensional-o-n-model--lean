module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! At radius s divided by a sufficiently large fixed number,
the same-row susceptibility pays for the six-face exit error and
the field cap together. The ratio can be chosen before the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

namespace Lower

variable {β : ℝ} {s B m : ℕ}

def expense : ℝ := 12*pointDecayConstant + 1
def portion (B : ℕ) : ℝ := (16 * slidingConstant * (B:ℝ)^2)⁻¹

theorem expense_pos : 0 < expense := by
  have hp := pointDecayConstant_pos
  unfold expense
  positivity

theorem portion_pos (hB : 1 ≤ B) : 0 < portion B := by
  have hh := slidingConstant_pos
  unfold portion
  positivity

theorem exists_ratio :
    ∃ B : ℕ, 6 ≤ B ∧ 54 * slidingConstant * expense ≤ B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (54 * slidingConstant * expense)
  exact ⟨max 6 B,le_max_left _ _,hB.le.trans (Nat.cast_le.mpr (le_max_right _ _))⟩

theorem lower (hb : β ∈ Set.Ioc 0 betaChi) (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hms : m ≤ s) (hs : s ≤ 2*B*m) :
    2 * (portion B * X β s) ≤ X β m / 2 := by
  have h₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₁ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hm.trans hms)
  have h₂ : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have hc := slidingConstant_pos
  have hp := free_regular hb
  have h := sliding_of_reflection hp.reflection hp.symmetric hp.nonneg hm hms
  have hu : X β s ≤ (2*(B:ℝ)*m)^2 * (slidingConstant * (X β m / (m:ℝ)^2)) := by
    refine ((div_le_iff₀' (by positivity)).mp h).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₁.le (by exact_mod_cast hs) _)
      (mul_nonneg hc.le (div_nonneg (positive hb _).le (sq_nonneg _)))
  unfold portion
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ (16*slidingConstant*(B:ℝ)^2)⁻¹ by positivity))
    zero_le_two).trans_eq ?_
  field_simp
  ring

theorem paid (hb : β ∈ Set.Ioc 0 betaChi) (hm : 1 ≤ m)
    (hms : m ≤ s) (hs : 54 * slidingConstant * expense * m ≤ s) :
    ((box m).card:ℝ) * (12 * axial (XY.freeState β) s + level β s ^ 2) ≤ X β m / 2 := by
  have h₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₁ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hm.trans hms)
  have hc := slidingConstant_pos
  have he := expense_pos
  have hx := positive hb m
  have hp := free_regular hb
  have h := sliding_of_reflection hp.reflection hp.symmetric hp.nonneg hm hms
  have hcard : ((box m).card:ℝ) ≤ 27*(m:ℝ)^3 := by
    have h' := StatisticalMechanics.Stiffness.Compact.box_card_le 1 hm
    norm_num at h'
    exact h'
  have ha : axial (XY.freeState β) s ≤ pointDecayConstant * (X β s / (s:ℝ)^3) :=
    Record.Axis.regular_upper hp (hm.trans hms)
  have hu : 12 * axial (XY.freeState β) s + level β s ^ 2 ≤
      expense * (X β s / (s:ℝ)^2) / s := by
    rw [level_sq hb,expense,show (12 * pointDecayConstant + 1) * (X β s / (s:ℝ)^2) / s =
      (12 * pointDecayConstant + 1) * (X β s / (s:ℝ)^3) by field_simp]
    linarith only [ha]
  calc
    _ ≤ 27*(m:ℝ)^3 * (expense * (slidingConstant * (X β m / (m:ℝ)^2)) / s) :=
      mul_le_mul hcard (hu.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h he.le) h₁.le))
        (add_nonneg (mul_nonneg (by norm_num) (hp.axial_nonneg _)) (sq_nonneg _)) (by positivity)
    _ = (54 * slidingConstant * expense * m) * (X β m / (2*s)) := by field_simp; norm_num
    _ ≤ s * (X β m / (2*s)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

end Lower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

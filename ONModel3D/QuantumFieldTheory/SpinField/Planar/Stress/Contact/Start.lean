module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.WidthBound

/-! The first restoration cube contains the entire radial window and
begins beyond all fixed lattice thresholds. Its physical size is still
uniformly comparable to the dyadic shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {b : Spacing} {t₀ j : ℕ} {L : ℝ} {D : Calibration} {k : ℕ} {W : Part → Width}

def firstCube (t₀ : ℕ) (b : Spacing) (j : ℕ) : ℕ := t₀ + ⌈4 * shellSize j / b.val⌉₊

theorem firstCube_lower (t₀ : ℕ) (b : Spacing) (j : ℕ) : t₀ ≤ firstCube t₀ b j :=
  Nat.le_add_right _ _

theorem firstCube_window (t₀ : ℕ) (b : Spacing) (j : ℕ) :
    ⌈4 * shellSize j / b.val⌉₊ ≤ firstCube t₀ b j := Nat.le_add_left _ _

theorem firstCube_near (t₀ : ℕ) (b : Spacing) (j : ℕ) : nearRadius b j ≤ firstCube t₀ b j := by
  refine (Nat.ceil_mono ?_).trans (firstCube_window t₀ b j)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (shellSize_pos j).le) b.property.le

theorem firstCube_large (t₀ : ℕ) (b : Spacing) (j : ℕ) :
    shellSize j ≤ b.val * firstCube t₀ b j := by
  have h : 4 * shellSize j / b.val ≤ firstCube t₀ b j :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (firstCube_window t₀ b j))
  exact le_trans (by linarith only [shellSize_pos j]) ((div_le_iff₀' b.property).mp h)

theorem firstCube_small (t₀ : ℕ) (hb : b.val ≤ shellSize j) :
    b.val * firstCube t₀ b j ≤ ((t₀ : ℝ) + 5) * shellSize j := by
  have hh := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (shellSize_pos j).le) b.property.le)
  have hu := mul_lt_mul_of_pos_left hh b.property
  rw [mul_add, mul_div_cancel₀ _ b.property.ne', mul_one] at hu
  rw [firstCube, Nat.cast_add]
  linarith only [hb, hu, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) t₀)]

theorem firstCube_tensor (t₀ : ℕ) (hL : 1 ≤ L)
    (hj : stopRadius L b D k W ≤ shellSize j) :
    tensorRadius D k W ≤ firstCube t₀ b j := by
  have ht := le_mul_of_one_le_left (mul_nonneg b.property.le
    (Nat.cast_nonneg (α := ℝ) (tensorRadius D k W))) hL
  exact Nat.cast_le (α := ℝ) |>.mp <| (mul_le_mul_iff_right₀ b.property).mp
    (ht.trans (hj.trans (firstCube_large t₀ b j)))

theorem firstCube_region (hb : b.val ≤ shellSize j) {R : ℝ}
    (hR : 8 * ((t₀ : ℝ) + 5) ≤ R) : 8 * (b.val * firstCube t₀ b j) ≤ R * shellSize j := by
  refine (mul_le_mul_of_nonneg_left (firstCube_small t₀ hb) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hR (shellSize_pos j).le

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

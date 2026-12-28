module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Peak

/-! The loss for changing scales is the ratio of the two
susceptibilities divided by the ratio of the radii, up to the constant
in the layer spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical
open NonGaussian (betaChi)

variable {β C m R H K : ℝ} {s r n : ℕ}

theorem normalize (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) :
    Wire.weight β s * level β s = X β s := by
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [weight_eq hb hs, mul_assoc, ← sq, level_sq hb]
  field_simp

theorem compare_rows (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hC : 0 ≤ C) (h : quotient β s ≤ C * quotient β r)
    (hn : s ≤ n * (32*r)) :
    X β s ≤ 32*C*n*X β r := by
  have h₁ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h₂ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  unfold quotient at h
  rw [div_le_iff₀' h₁] at h
  exact h.trans ((mul_le_mul_of_nonneg_right
    (show (s:ℝ) ≤ n*(32*(r:ℝ)) by exact_mod_cast hn)
    (mul_nonneg hC (div_nonneg (positive hb r).le h₂.le))).trans_eq (by field_simp))

theorem trade (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (h : quotient β s ≤ C * quotient β r)
    (hn : s ≤ n * (32*r))
    (hc : (n:ℝ) * (((box r).card:ℝ) * m) * level β r ^ 2 ≤
      K * R * (H * level β s)) :
    m * Wire.weight β s ≤ 32*C*K*H * R := by
  have h₁ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₂ : (r:ℝ)^3 ≤ (box r).card := by exact_mod_cast cube_le_card_box r
  have ht := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hm) (Nat.cast_nonneg (α:=ℝ) n))
    (sq_nonneg (level β r))).trans hc
  rw [level_sq hb] at ht
  apply le_of_mul_le_mul_right _ (level_pos hb hs)
  rw [mul_assoc m,normalize hb hs]
  calc
    _ ≤ m * (32*C*n*X β r) :=
      mul_le_mul_of_nonneg_left (compare_rows hb hs hr hC h hn) hm
    _ = 32*C * (n * ((r:ℝ)^3 * m) * (X β r / (r:ℝ)^3)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (show 0 ≤ 32*C by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

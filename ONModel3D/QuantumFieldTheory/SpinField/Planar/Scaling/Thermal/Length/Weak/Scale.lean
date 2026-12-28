module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Normalize the one-root field test by the row's own density.
The sliding estimate ensures a prescribed field cap fits at a
smaller scale, uniformly even beyond the mass window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {β H : ℝ} {s r B : ℕ}

def level (β : ℝ) (r : ℕ) := Real.sqrt (X β r / (r:ℝ)^3)

theorem level_pos (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) : 0 < level β r :=
  Real.sqrt_pos_of_pos (div_pos (positive hb _) (pow_pos (Nat.cast_pos.mpr hr) _))

theorem level_sq (hb : β ∈ Set.Ioc 0 betaChi) (r : ℕ) :
    level β r ^ 2 = X β r / (r:ℝ)^3 :=
  Real.sq_sqrt (div_nonneg (positive hb _).le (by positivity))

theorem weight_eq (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) :
    Wire.weight β r = (r : ℝ)^3 * level β r := by
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy := positive hb r
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (level_pos hb hr).le)).mp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ)^3 * X β r), mul_pow, level_sq hb]
  field_simp

theorem level_slide (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hs : H^2 * slidingConstant * r ≤ s) :
    H * level β s ≤ level β r := by
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (s : ℝ) := Nat.cast_pos.mpr (hr.trans hrs)
  have ht := free_regular hb
  have h := sliding_of_reflection ht.reflection ht.symmetric ht.nonneg hr hrs
  apply le_of_sq_le_sq _ (level_pos hb hr).le
  rw [mul_pow,level_sq hb,level_sq hb]
  calc
    _ = (H^2 / (s:ℝ)) * (X β s / (s:ℝ)^2) := by field_simp
    _ ≤ (H^2 / (s:ℝ)) * (slidingConstant * (X β r / (r:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = H^2 * slidingConstant * r * (X β r / ((s:ℝ) * (r:ℝ)^3)) := by field_simp
    _ ≤ s * (X β r / ((s:ℝ) * (r:ℝ)^3)) :=
      mul_le_mul_of_nonneg_right hs (div_nonneg (positive hb r).le (by positivity))
    _ = _ := by field_simp

theorem level_weight (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hB : s ≤ B*r) (hl : level β s ≤ level β r) :
    Wire.weight β s ≤ (B:ℝ)^3 * (level β r * (box (3*r)).card) := by
  rw [weight_eq hb hs]
  have hc : (r:ℝ)^3 ≤ (box (3*r)).card := by
    exact_mod_cast (Nat.pow_le_pow_left (show r ≤ 3*r by omega) 3).trans (cube_le_card_box (3*r))
  have h : (s:ℝ)^3 ≤ (B:ℝ)^3 * (box (3*r)).card := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg s)
      (show (s:ℝ) ≤ (B:ℝ)*r by exact_mod_cast hB) 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact (mul_le_mul h hl (level_pos hb hs).le (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

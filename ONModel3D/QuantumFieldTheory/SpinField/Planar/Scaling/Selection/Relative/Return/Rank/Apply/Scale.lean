module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Scale.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On sufficiently fine meshes the physical aperture ratio and
its discrete counterpart differ by absolute factors only. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Critical
open Forecast (apertureRadius screenRadius)

theorem physical_ratio_le {a : Spacing} {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hh : 2 ≤ r/a.val) (hs : 1 ≤ screenRadius b a) :
    r/b ≤ (apertureRadius r a:ℝ)/screenRadius b a := by
  have ha : 0 < a.val := a.property
  have h₁ : r/a.val/2 ≤ (apertureRadius r a:ℝ) := by
    have h := Nat.lt_floor_add_one (r/a.val)
    change r/a.val < (apertureRadius r a:ℝ)+1 at h
    linarith only [h,hh]
  have h₂ : (screenRadius b a:ℝ) ≤ b/(400*a.val) := Nat.floor_le (by positivity)
  have h₀ : (0:ℝ) < screenRadius b a := by exact_mod_cast (show 0 < screenRadius b a by omega)
  calc
    _ ≤ 200*(r/b) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = (r/a.val/2)/(b/(400*a.val)) := by field_simp; norm_num
    _ ≤ _ := by gcongr

theorem layerSqrt {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (i : ℕ) :
    Real.sqrt (K*(C*((i:ℝ)+1)^12+1)) ≤ Real.sqrt (K*(C+1))*((i:ℝ)+1)^6 := by
  have hu : (1:ℝ) ≤ ((i:ℝ)+1)^12 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have he : (((i:ℝ)+1)^12) = ((((i:ℝ)+1)^6)^2) := by rw [← pow_mul]
  calc
    _ ≤ Real.sqrt (K*((C+1)*((i:ℝ)+1)^12)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ hK
      rw [add_mul,one_mul]
      exact add_le_add le_rfl hu
    _ = _ := by
      rw [← mul_assoc,Real.sqrt_mul (by positivity),he,Real.sqrt_sq (by positivity)]

theorem sqrtRatio {K t e : ℝ} (hK : 0 ≤ K) (ht : 0 < t) :
    Real.sqrt (K*t^(2+e)) = Real.sqrt K * t^(1+e/2) := by
  rw [Real.sqrt_mul hK,Real.sqrt_eq_rpow (t^(2+e)),← Real.rpow_mul ht.le]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Mixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A uniform coefficient for the high moment of the relative loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window

open Energy

def cutoff (Z : ℝ) := (256*(8*Z^2+2))⁻¹

def factor (Z K : ℝ) (k : ℕ) := multiplier Z (cutoff Z) 1 k * K^k

theorem cutoff_pos (Z : ℝ) : 0 < cutoff Z := by
  unfold cutoff
  positivity

theorem cutoff_small (Z : ℝ) : 256*(8*Z^2+2)*cutoff Z ≤ 1 := by
  rw [cutoff,mul_inv_cancel₀ (by positivity : 256*(8*Z^2+2) ≠ 0)]

theorem factor_pos (Z : ℝ) {K : ℝ} (hK : 0 < K) (k : ℕ) : 0 < factor Z K k := by
  unfold factor multiplier
  have hc := cutoff_pos Z
  positivity

theorem price_le {r x e K : ℝ} (Z : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) (hK : 0 < K) (hx : 0 ≤ x)
    (he : e ≤ (K*x)^k) :
    multiplier Z (cutoff Z) r k * e ≤ factor Z K k * (x/r)^k := by
  have hc := cutoff_pos Z
  have hp := hr.1
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ multiplier Z (cutoff Z) r k by
    unfold multiplier; positivity)).trans ?_
  calc
    _ = (factor Z K k * (x/r)^k) * r := by
      unfold factor multiplier
      rw [div_pow, mul_pow (cutoff Z) r, mul_pow K x,
        show r^k = r^(k-1)*r by rw [← pow_succ,Nat.sub_add_cancel hk],mul_one]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right
      (mul_nonneg (factor_pos Z hK k).le (pow_nonneg (div_nonneg hx hp.le) _))
      (hr.2.trans (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window
end

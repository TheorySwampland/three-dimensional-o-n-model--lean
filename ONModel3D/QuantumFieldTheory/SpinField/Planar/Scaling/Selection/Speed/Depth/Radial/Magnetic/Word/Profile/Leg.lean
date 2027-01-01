module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Binomial

/-! Once the three linear inputs are bounded, the reference
root and the calibrated forecast cost a common polynomial power
of that bound. The exponent is independent of the record space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open scoped Classical

def degree (k : ℕ) := (k+3)*k + 2

theorem degree_ge (k : ℕ) : k+1 ≤ degree k := by
  unfold degree
  have h := Nat.le_mul_of_pos_left k (by omega : 0 < k+3)
  omega

theorem leg_bound (k : ℕ) (u : Input) {B : ℝ} (hb : 1 ≤ B)
    (hd : testNorm k 1 u.density ≤ B)
    (hp : testNorm k 1 u.pair ≤ B)
    (hm : testNorm k 1 u.marked ≤ B) :
    let R := (rootCost k * B)^degree k
    testNorm k 1 u.forecast.d ≤ R ∧ testNorm k 1 u.forecast.u ≤ R ∧
      testNorm k 1 u.forecast.f ≤ R := by
  let A := rootCost k * B
  have hc := four_le k
  have h₀ : 4 ≤ A := hc.trans (le_mul_of_one_le_right (by linarith) hb)
  have h₁ : 1 ≤ A := by linarith
  have h₂ : B ≤ A := le_mul_of_one_le_left (zero_le_one.trans hb) (by linarith)
  have ha := zero_lt_one.trans_le h₁
  have hr : testNorm k 1 u.forecast.u ≤ A^(k+1) := root_bound k u.pair u.pair_zero hb hp
  have hu : testNorm k 1 (u.forecast.d*u.forecast.u) ≤ A^(k+2) := by
    rw [pow_succ']
    exact (map_mul_le_mul ..).trans (mul_le_mul (hd.trans h₂) hr (apply_nonneg ..) ha.le)
  have hz : constantCoeff (u.forecast.d*u.forecast.u) = 1 := by
    rw [map_mul,← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
      u.forecast.marginal,u.forecast.root,one_mul]
  have hh : 2 * (1 + testNorm k 1 (u.forecast.d*u.forecast.u)) ≤ A^(k+3) := by
    rw [pow_succ']
    linarith only [hu,one_le_pow₀ h₁ (n := k+2),mul_le_mul_of_nonneg_right h₀
      (pow_nonneg ha.le (k+2))]
  have hn : testNorm k 1 (u.forecast.d*u.forecast.u)⁻¹ ≤ A^((k+3)*k+1) := by
    rw [pow_succ,pow_mul]
    have hx := apply_nonneg (testNorm k 1) (u.forecast.d*u.forecast.u)
    exact (Density.inverse_bound k _ hz).trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity) hh _) (by linarith) (by norm_num) (by positivity))
  refine ⟨hd.trans (h₂.trans (le_self_pow₀ h₁ (by unfold degree; omega))),
    hr.trans (pow_le_pow_right₀ h₁ (degree_ge k)),?_⟩
  rw [degree,pow_succ]
  exact (map_mul_le_mul (testNorm k 1) (u.forecast.d*u.forecast.u)⁻¹ u.marked).trans
    (mul_le_mul hn (hm.trans h₂) (apply_nonneg ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end

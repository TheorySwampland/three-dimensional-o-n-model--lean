module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The truncation to the unit interval and the regularized square root of
a quotient are admissible functions of two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq measurable_clip)

theorem clip_sub (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  rw [max_comm 0,max_comm 0,min_comm 1,min_comm 1]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_inf_sub_inf_le_abs _ _ _)

theorem rule_clip : Rule 1 (fun x _ => clip x) where
  nonneg := zero_le_one
  measurable := measurable_clip.comp measurable_fst
  le_one x _ := (abs_of_nonneg (clip_nonneg x)).trans_le (clip_le_one x)
  modulus x y x' y' := by
    have h := clip_sub x x'
    have h₁ : |clip x - clip x'| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [clip_nonneg x,clip_nonneg x',clip_le_one x,clip_le_one x']
    rw [← sq_abs,one_mul]
    nlinarith only [h,h₁,abs_nonneg (clip x - clip x'),abs_nonneg (y-y')]

/-- The regularized square root of a quotient, scaled into the unit interval. -/
def quotient (r x y : ℝ) : ℝ := √(r * clip x / (clip y + r))

theorem quotient_nonneg (r x y : ℝ) : 0 ≤ quotient r x y := Real.sqrt_nonneg _

theorem quotient_eq {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    √(x / (y + r)) = (√r)⁻¹ * quotient r x y := by
  rw [quotient,clip_eq hx hx',clip_eq hy hy',mul_div_assoc,Real.sqrt_mul hr.le,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']

theorem sqrt_sub_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (√x - √y)^2 ≤ |x - y| := by
  have h₀ := Real.sqrt_nonneg x
  have h₁ := Real.sqrt_nonneg y
  have h₂ := Real.sq_sqrt hx
  have h₃ := Real.sq_sqrt hy
  rcases le_total (√x) (√y) with h | h
  · refine le_trans ?_ (neg_le_abs _)
    nlinarith only [h,h₀,h₁,h₂,h₃]
  · refine le_trans ?_ (le_abs_self _)
    nlinarith only [h,h₀,h₁,h₂,h₃]

theorem rule_quotient {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : Rule r⁻¹ (quotient r) where
  nonneg := (inv_pos.mpr hr).le
  measurable := ((measurable_const.mul (measurable_clip.comp measurable_fst)).div
    ((measurable_clip.comp measurable_snd).add_const r)).sqrt
  le_one x y := by
    have hx := clip_nonneg x
    have hy := clip_nonneg y
    have hd : 0 < clip y + r := by linarith only [hy,hr]
    rw [abs_of_nonneg (quotient_nonneg _ _ _),quotient]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow,div_le_one hd]
    nlinarith only [hx,hy,hr,clip_le_one x]
  modulus x y x' y' := by
    let u := clip x
    let u' := clip x'
    let v := clip y
    let v' := clip y'
    have hu : 0 ≤ u := clip_nonneg x
    have hu' : 0 ≤ u' := clip_nonneg x'
    have hu₁ : u' ≤ 1 := clip_le_one x'
    have hv : 0 ≤ v := clip_nonneg y
    have hv' : 0 ≤ v' := clip_nonneg y'
    have hd : 0 < v + r := by linarith only [hv,hr]
    have hd' : 0 < v' + r := by linarith only [hv',hr]
    refine (sqrt_sub_sq (div_nonneg (mul_nonneg hr.le hu) hd.le)
      (div_nonneg (mul_nonneg hr.le hu') hd'.le)).trans ?_
    have he : r * u / (v + r) - r * u' / (v' + r) =
        (r / (v + r)) * (u - u') + ((r / (v + r)) * (u' / (v' + r))) * (v' - v) := by
      field_simp
      ring
    have h₁ : r / (v + r) ≤ 1 := (div_le_one hd).mpr (by linarith only [hv])
    have h₁' : 0 ≤ r / (v + r) := (div_pos hr hd).le
    have h₂ : u' / (v' + r) ≤ r⁻¹ := by
      rw [← one_div]
      exact div_le_div₀ zero_le_one hu₁ hr (by linarith only [hv'])
    have h₂' : 0 ≤ u' / (v' + r) := div_nonneg hu' hd'.le
    have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr'
    have hx := clip_sub x x'
    have hy := (abs_sub_comm (clip y') (clip y)).trans_le (clip_sub y y')
    change |r * u / (v + r) - r * u' / (v' + r)| ≤ _
    rw [he,mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg h₁']
      exact mul_le_mul (h₁.trans hi) hx (abs_nonneg _) (inv_pos.mpr hr).le
    · rw [abs_mul,abs_of_nonneg (mul_nonneg h₁' h₂')]
      exact mul_le_mul ((mul_le_of_le_one_left h₂' h₁).trans h₂) hy (abs_nonneg _)
        (inv_pos.mpr hr).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end

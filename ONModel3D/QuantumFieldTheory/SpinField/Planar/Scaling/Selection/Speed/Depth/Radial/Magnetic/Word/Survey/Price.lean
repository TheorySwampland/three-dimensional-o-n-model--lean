module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Quartic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Polynomial

/-! Make an arbitrary inverse power of the input radius pay a
prescribed exponential precision in the zoom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Filter
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology
variable {C B : ℝ} {b d D : ℕ}

theorem amplify (hB : 1 ≤ B) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C * ((2*B)⁻¹)^j ≤ (B⁻¹)^j := by
  have hb := zero_lt_one.trans_le hB
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)] with j hj
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq ?_
  rw [← mul_pow,mul_inv,← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]


theorem zoom_top (hD : 1 ≤ D) (hb : 1 < b) :
    Tendsto (fun j : ℕ => D*b^j) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hD)
    (tendsto_pow_atTop_atTop_of_one_lt hb)

theorem zoom_price (hB : 1 ≤ B) (hD : 1 ≤ D) (hb : 1 < b) (C : ℝ) :
    ∃ p : ℕ, ∀ᶠ j : ℕ in atTop, ∀ x : ℝ,
      stageWeight p (D*b^j) * x ≤ C → x ≤ (B⁻¹)^j := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one (show 0 < (2*B)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hb')
  refine ⟨p,?_⟩
  filter_upwards [amplify hB |C|] with j hj x hx
  have hu : 0 < stageWeight p (D*b^j) := by unfold stageWeight; positivity
  have hh : (b:ℝ)^j ≤ ((D*b^j:ℕ):ℝ) + 1 := by
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast Nat.le_mul_of_pos_left (b^j) hD
  have h₁ : (stageWeight p (D*b^j))⁻¹ ≤ ((2*B)⁻¹)^j := by
    rw [stageWeight,← inv_pow]
    refine (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hh) p).trans ?_
    rw [← inv_pow,pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) hp.le j
  refine le_trans ?_ hj
  rw [mul_comm] at hx
  exact ((le_div_iff₀ hu).mpr hx).trans (by
    rw [div_eq_mul_inv]; exact mul_le_mul (le_abs_self _) h₁ (by positivity) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end

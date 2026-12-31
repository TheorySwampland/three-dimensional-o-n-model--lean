module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed-order local stencil may spend three parent widths
per sweep. Starting in any allowed deletion window, the entire
cone stays in the interior of a sufficiently large top block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Reference Reflect.Readout Translation

variable {B C : ℝ}

private theorem eventual_room (hB : 1 < B) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, 1+C*(2*j+2) ≤ B^j/8 := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hB
  have hu := tendsto_pow_const_div_const_pow_of_one_lt 0 hB
  simp only [pow_one] at ht
  simp only [pow_zero] at hu
  have hv := (ht.const_mul (2*C)).add (hu.const_mul (1+2*C))
  rw [mul_zero,mul_zero,add_zero] at hv
  filter_upwards [hv.eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with j hj
  have hb := zero_lt_one.trans hB
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (pow_pos hb _)] at hj
  linarith only [hj]

theorem interior (hB : 2 ≤ B) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n,
      ∀ j ≤ m/2, ∀ a ≤ 3*(m/4), ∀ y : Site,
        ‖y-x‖ ≤ C*((a:ℝ)+1)*B^j → ‖y‖ ≤ B^m/8 := by
  have hb := one_lt_two.trans_le hB
  have hp := zero_lt_one.trans hb
  have hd : Tendsto (fun m : ℕ => m/2) atTop atTop :=
    tendsto_atTop.2 fun p => (eventually_ge_atTop (2*p)).mono fun _ h => by omega
  filter_upwards [hd.eventually (eventual_room hb C)] with m hm n hn x hx j hj a ha y hy
  let u := m/2
  have he : ‖x‖ ≤ B^u := by
    have ht := Critical.mem_box_norm.mp hx
    rw [Translation.radius,Nat.cast_pow,Nat.cast_ofNat] at ht
    exact ht.trans ((pow_le_pow_left₀ (by norm_num) hB n).trans
      (pow_le_pow_right₀ hb.le (by unfold u; omega)))
  have hs : (a:ℝ)+1 ≤ 2*u+2 := by
    exact_mod_cast (by unfold u; omega : a+1 ≤ 2*u+2)
  have hz : ‖y-x‖ ≤ C*(2*u+2)*B^u :=
    hy.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hC)
      (pow_le_pow_right₀ hb.le hj) (pow_nonneg hp.le _) (by positivity))
  calc
    ‖y‖ ≤ ‖y-x‖ + ‖x‖ := norm_le_norm_sub_add y x
    _ ≤ C*(2*u+2)*B^u + B^u := add_le_add hz he
    _ = (1+C*(2*u+2))*B^u := by ring
    _ ≤ B^u/8*B^u := mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le u)
    _ = B^(u+u)/8 := by rw [pow_add]; ring
    _ ≤ B^m/8 := div_le_div_of_nonneg_right (pow_le_pow_right₀ hb.le
      (by unfold u; omega)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Cost

/-! Absorb the fixed polynomial loss, both normalizations, and
the prices of the two elimination polynomials into one error of
order minus eleven. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat.Dyadic

variable {ρ α s J D K V W : ℝ} {r u : List ℝ}

private theorem one_error (hs : 1 ≤ s) (hK : 1 ≤ K) (hKs : K ≤ s)
    (hρ : 0 < ρ) (hr : ρ ≤ s ^ (-α)) (hJ : 1 ≤ J)
    (hV : V ≤ s ^ W) (hpay : W+D+13 ≤ α*J) :
    V * (K*s^D*ρ^J) ≤ s ^ (-(12:ℝ)) := by
  have hp := zero_lt_one.trans_le hs
  have hK' := zero_lt_one.trans_le hK
  refine (mul_le_mul hV (mul_le_mul (mul_le_mul_of_nonneg_right hKs (by positivity))
    (Real.rpow_le_rpow hρ.le hr (zero_le_one.trans hJ)) (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul hp.le,mul_comm s (s ^ D),← Real.rpow_add_one hp.ne']
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hpay])

theorem combined_error {U : ℝ} (hs : 1 ≤ s) (hK : 1 ≤ K) (hKs : 4*K ≤ s)
    (hρ : 0 < ρ) (hρ' : ρ ≤ s ^ (-α)) (hJ : 1 ≤ J)
    (hU : U ≤ s ^ W) (hV : V ≤ s ^ W) (hpay : W+D+13 ≤ α*J)
    (hr : Stable r) (hu : Stable u) (hrK : price r ≤ K) (huK : price u ≤ K) :
    (price u * (U * (K*s^D*ρ^J)) + price r * (V * (K*s^D*ρ^J))) / (1 - 1/2) ≤
      s ^ (-(11:ℝ)) := by
  have hp := zero_lt_one.trans_le hs
  have hk : K ≤ s := by linarith only [hKs,hK]
  have hh {R : ℝ} (hR : R ≤ s ^ W) {v : List ℝ} (hv : Stable v) (hv' : price v ≤ K) :
      price v * (R * (K*s^D*ρ^J)) ≤ K * s ^ (-(12:ℝ)) :=
    (mul_le_mul_of_nonneg_left (one_error hs hK hk hρ hρ' hJ hR hpay)
      (zero_le_one.trans (price_ge hv))).trans (mul_le_mul_of_nonneg_right hv' (by positivity))
  have hl := mul_le_mul_of_nonneg_right hKs (Real.rpow_nonneg hp.le (-(12:ℝ)))
  rw [mul_comm s _,← Real.rpow_add_one hp.ne',show -(12:ℝ)+1 = -11 by norm_num] at hl
  rw [div_le_iff₀ (by norm_num : 0 < (1:ℝ)-1/2)]
  linarith only [hl,hh hU hu huK,hh hV hr hrK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

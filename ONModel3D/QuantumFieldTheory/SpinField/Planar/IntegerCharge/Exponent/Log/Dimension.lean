module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Result

/-! A power saving forces a positive excess exponent. A lower bound
for the charge along arbitrarily large indices gives the non-strict
upper bound on its dimension. Neither comparison requires bounded
drift of the logarithm from its limiting slope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open NonGaussian Scaling.Collision Filter
open Growth.History (mass density charge)

variable {ν : State} {Δ α D : ℝ}

theorem charge_approx (hm : Approx (mass ν) (3-2*Δ)) (he : Approx (excess ν) α) :
    Approx (charge ν) (-(2*Δ+α)) := by
  intro ε hε
  obtain ⟨C,hC,hM⟩ := hm _ (half_pos hε)
  obtain ⟨B,hB,hE⟩ := he _ (half_pos hε)
  refine ⟨C+B,add_nonneg hC hB,fun i j hij => ?_⟩
  have hid : charge ν j - charge ν i - -(2*Δ+α) * ((j : ℝ) - i) =
      (mass ν j - mass ν i - (3-2*Δ) * ((j : ℝ) - i)) -
      (excess ν j - excess ν i - α * ((j : ℝ) - i)) := by
    unfold excess density
    ring
  rw [hid]
  exact (abs_sub _ _).trans ((add_le_add (hM i j hij) (hE i j hij)).trans_eq (by ring))

private theorem slope_le {u : ℕ → ℝ} {p q B : ℝ} (hu : Approx u p)
    (hb : ∃ᶠ j : ℕ in atTop, q * j ≤ u j + B) : q ≤ p := by
  by_contra! h
  have hδ := half_pos (sub_pos.mpr h)
  obtain ⟨C,_,hc⟩ := hu _ hδ
  have ht : ∀ᶠ j : ℕ in atTop, (C + u 0 + B) / ((q-p)/2) < (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨j,hj,hj'⟩ := (hb.and_eventually ht).exists
  have hu' := (abs_le.mp (hc 0 j (Nat.zero_le _))).2
  rw [Nat.cast_zero,sub_zero] at hu'
  linarith only [hj,hu',(div_lt_iff₀' hδ).mp hj']

theorem positive (hν : IsFreeBoundaryState betaChi ν) (he : Approx (excess ν) α) :
    0 < α := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := Growth.charge_two_power_bound ν hν
  refine hδ.trans_le (slope_le (B := Real.logb 2 C) he (Eventually.frequently ?_))
  refine Eventually.of_forall fun j => ?_
  have hr : 1 ≤ (2:ℕ)^j := one_le_pow₀ (by decide)
  have hd : 0 < boxSum ν (2^j) / ((↑((2:ℕ)^j) : ℝ)^3) :=
    div_pos (Threshold.boxSum_pos hν _) (by positivity)
  have hl := Real.logb_le_logb_of_le one_lt_two (relative_pos hν hr)
    ((div_le_iff₀ hd).mpr (hb _ hr))
  rw [log_relative hν, Nat.cast_pow, Nat.cast_two, Real.logb_mul hC.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Budget.logb_two_pow] at hl
  linarith only [hl]

theorem dimension (hf : ChargeFloor ν) (hc : Approx (charge ν) (-D)) : D ≤ 3/2 := by
  by_contra! h
  have hε := half_pos (sub_pos.mpr h)
  have hs := slope_le (B := 0) (q := -(3/2 + (D-3/2)/2)) hc
    (by simpa only [add_zero] using hf _ hε)
  linarith only [hs,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

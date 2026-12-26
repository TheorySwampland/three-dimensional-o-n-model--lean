module

public import ONModel3D.StatisticalMechanics.Susceptibility.Parameter.Width
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! All scalar estimates in the allowed time window follow once the logarithm
lies between two and the one-hundredth power of the susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter

open Annulus (width)
open Filter

theorem bounds {s : ℝ} {n : ℕ} (hs : 1 ≤ s) (hL : 2 ≤ Real.log s)
    (hlog : Real.log s ≤ s ^ (1/100 : ℝ))
    (hn : s ^ (24/25 : ℝ) ≤ (n : ℝ)) (hn' : (n : ℝ) ≤ s ^ (49/50 : ℝ)) : Bounds s n := by
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_two.trans_le hL
  have hw : 0 < width s := div_pos hp (Real.sqrt_pos.mpr hl)
  have he : ε s ≤ (Real.log s)⁻¹ := by rw [ε_eq hp.le]; exact inv_anti₀ hl hlog
  have he₂ : ε s ≤ 1/2 := by rw [one_div]; exact he.trans (inv_anti₀ zero_lt_two hL)
  have he₁ : ε s ≤ 1 := he₂.trans (by norm_num)
  have he₀ := ε_pos hp
  have ht := time_le hp hl he he₂ hn'
  have hn₂ : 2 ≤ (n : ℝ) := hL.trans (hlog.trans
    ((Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1/100 : ℝ) ≤ 24/25)).trans hn))
  have ha {a : ℝ} (hle : 4 * width s ≤ a) : 0 < a := (by positivity : 0 < 4 * width s).trans_le hle
  have hδ := loss_div_le hp he₁
  refine ⟨hs, hl, hw, he₀, he₁, v_pos hp, v_le hs, ?_, width_eq hl, ?_, slice_le hs hl he he₁ hn,
    ?_, fun _ h h' => weak_le hp hl he (ha h) h', ?_, ?_, ?_,
    fun _ h h' => (tail_le hs hn).trans (ratio_le hp hl he (ha h) h')⟩
  · rw [δ_eq hp]
    exact pow_nonneg he₀.le _
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [ht, hn₂]) 2
  · intro a h _
    linarith only [h, ht, hn₂]
  · intro a h h'
    rw [δ_eq hp, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_of_le_one he₀.le he₁ (by decide : 2 ≤ 8)).trans
      (pow_le_pow_left₀ he₀.le (weak_le hp hl he (ha h) h') 2)
  · rw [mul_div_assoc, div_eq_mul_inv s (Real.log s)]
    refine mul_le_mul_of_nonneg_left (hδ.trans ?_) hp.le
    exact (pow_le_pow_of_le_one he₀.le he₁ (by decide : 1 ≤ 3)).trans (by simpa using he)
  · intro a h h'
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans (ratio_le hp hl he (ha h) h')

/-- Simultaneous validity for all time windows in the common power range. -/
theorem eventually : ∀ᶠ s : ℝ in atTop, ∀ n : ℕ,
    s ^ (24/25 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ s ^ (49/50 : ℝ) → Bounds s n := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).bound
    (c := 1) zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
    hlog] with s hs hl h
  have hp := zero_lt_one.trans_le hs
  rw [Real.norm_of_nonneg (Real.log_nonneg hs), Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    one_mul] at h
  exact fun _ => bounds hs hl h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter
end

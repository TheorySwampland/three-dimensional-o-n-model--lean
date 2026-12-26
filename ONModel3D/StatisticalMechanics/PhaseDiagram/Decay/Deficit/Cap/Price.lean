module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Size

/-! Polynomial choices of the thresholds for the subdivision, the low martingale
estimates and the marked union bound. The constants are independent of the number of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Filter


namespace Trial

variable {r : ℕ} {B V c b : ℝ}

theorem lowError_le (h : 512 ≤ B) (hr : r ≤ B) :
    lowError r B⁻¹ ≤ (B⁻¹)^24 := by
  have hp : 1 ≤ B := by linarith
  have he : 0 < B := zero_lt_one.trans_le hp
  have hm : 512*(r:ℝ)^4 ≤ B^5 := by
    rw [show B^5 = B * B^4 by ring]
    exact mul_le_mul h (pow_le_pow_left₀ r.cast_nonneg hr _) (by positivity) he.le
  calc
    _ = 512*(r:ℝ)^4 * (B⁻¹)^2000 := by unfold lowError; ring
    _ ≤ B^5 * (B⁻¹)^2000 := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ B^5 * (B⁻¹)^29 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp) (by decide)) (by positivity)
    _ = _ := by field_simp

theorem highError_le (h : 512 ≤ B) (hr : r ≤ B) :
    highError r (2^r*B) ≤ (B⁻¹)^24 := by
  have hp : 1 ≤ B := by linarith
  have he : 0 < B := zero_lt_one.trans_le hp
  have ht : (1:ℝ) ≤ 2^r := one_le_pow₀ one_le_two
  have h₁ : 2^r * ((2^r*B)⁻¹)^2000 ≤ (B⁻¹)^2000 := by
    rw [mul_inv, mul_pow,← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact le_self_pow₀ ht (by decide)
  calc
    _ = (128*r) * (2^r * ((2^r*B)⁻¹)^2000) := by unfold highError; ring
    _ ≤ B^2 * (B⁻¹)^26 := by
      refine mul_le_mul ?_ (h₁.trans (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hp) (by decide))) (by positivity) (by positivity)
      rw [sq]
      exact mul_le_mul (by linarith) hr (by positivity) he.le
    _ = _ := by field_simp

theorem chance_le (h : 512 ≤ B) (hr : r ≤ B) (hV : B ≤ V) :
    lowError r B⁻¹ + (B⁻¹)^2 + V^20 * (lowError r V⁻¹ + highError r (2^r * V)) ≤ B⁻¹ := by
  have hp : 1 ≤ B := by linarith
  have he : 0 < B := zero_lt_one.trans_le hp
  have hv : 0 < V := he.trans_le hV
  have h₁ : lowError r B⁻¹ ≤ (B⁻¹)^2 :=
    (lowError_le h hr).trans (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hp) (by decide))
  have h₂ : V^20 * (lowError r V⁻¹ + highError r (2^r * V)) ≤ (B⁻¹)^2 := by
    calc
      _ ≤ V^20 * ((V⁻¹)^24 + (V⁻¹)^24) :=
        mul_le_mul_of_nonneg_left (add_le_add (lowError_le (h.trans hV) (hr.trans hV))
          (highError_le (h.trans hV) (hr.trans hV))) (by positivity)
      _ = 2 / V^4 := by field_simp; ring
      _ ≤ (B⁻¹)^2 := by
        have h₃ : 2 ≤ V^2 := (show 2 ≤ V by linarith).trans
          (le_self_pow₀ (hp.trans hV) (by decide))
        rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact (mul_le_mul h₃ (pow_le_pow_left₀ he.le hV 2)
          (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  refine (add_le_add (add_le_add h₁ le_rfl) h₂).trans ?_
  field_simp
  linarith

theorem count_le (h : 512 ≤ B) (hr : (r:ℝ) ≤ B) (hb : 0 ≤ b) (h₁ : b ≤ B) :
    1 + r * (4 * (r:ℝ)^3 * b^2) ≤ ((B^25)⁻¹ ^ 8)^2 / 4 * ((B^25)^20 * (B⁻¹)^2) := by
  have hp : 1 ≤ B := by linarith
  have he : 0 < B := zero_lt_one.trans_le hp
  calc
    _ ≤ 1 + B * (4 * B^3 * B^2) := by gcongr
    _ = 1 + 4*B^6 := by ring
    _ ≤ 5*B^6 := by linarith [one_le_pow₀ (n := 6) hp]
    _ ≤ B^7 / 4 := by
      rw [show 7 = 6+1 from rfl,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (show 20 ≤ B by linarith) (show 0 ≤ B^6 by positivity)]
    _ ≤ B^98 / 4 := by gcongr; norm_num
    _ = _ := by field_simp

theorem shift_le (h : 100000 ≤ B) (hr : (r:ℝ) ≤ B) (hr₀ : 1 ≤ r) :
    100000*(B^25)⁻¹*(B^4)^4 ≤ (r:ℝ)⁻¹ ^ 3 := by
  have hp : 1 ≤ B := by linarith
  have he : 0 < B := zero_lt_one.trans_le hp
  have hr' : (0:ℝ) < r := by exact_mod_cast hr₀
  rw [inv_pow]
  field_simp
  exact (mul_le_mul h (pow_le_pow_left₀ r.cast_nonneg hr 3)
    (by positivity) he.le).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hp (by decide))

theorem increment_le (h : 512 ≤ B) (hc' : c ≤ B) :
    c*(2*((B^25)⁻¹ ^ 8)*B^4) ≤ ((B^25)⁻¹)^2 * (B^25)⁻¹ := by
  have hp : 1 ≤ B := by linarith
  have he : 0 < B := zero_lt_one.trans_le hp
  field_simp
  have h₁ : c * 2 ≤ B^2 := by
    rw [sq]
    exact mul_le_mul hc' (by linarith) (by norm_num) he.le
  exact h₁.trans (pow_le_pow_right₀ hp (by decide))

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end

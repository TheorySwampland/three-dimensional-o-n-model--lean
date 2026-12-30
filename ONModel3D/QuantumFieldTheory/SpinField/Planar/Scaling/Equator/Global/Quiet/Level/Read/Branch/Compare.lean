module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Branch.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform continuity of the actual charge for vectors with a
common preparation bound. The scale of the preparation of their
difference is chosen after the distance is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Real Mix
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {M P Q X F : VonNeumannAlgebra H} {Ω x y : H} {A B t : ℝ}

theorem Branch.gain_norm (h : Branch M Ω P Q X B) (hx : Available M Ω x A)
    (hf : Factor F) (hF : F ≤ X) (hn : ‖x‖ ≤ 1) :
    gain F P Q x ≤ 1500*(B*A^3)*√‖x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h₀|h₀
  · rw [norm_eq_zero.mp h₀.symm,gain_zero,norm_zero,sqrt_zero,mul_zero]
  have hr := sqrt_pos.mpr (sqrt_pos.mpr h₀)
  have hr' := sqrt_le_one.mpr (sqrt_le_one.mpr hn)
  have he : (√(√‖x‖))^4 = ‖x‖ := by
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (norm_nonneg _)]
  have hv : (√(√‖x‖))⁻¹^3 * ‖x‖ ≤ A := by
    rw [inv_pow,inv_mul_le_iff₀ (pow_pos hr 3)]
    refine he.symm.trans_le ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hr'.trans hx.one) (pow_nonneg hr.le _)
  have hh := h.gain_scale hx hf hF ((one_le_inv₀ hr).mpr hr') hv
  rw [inv_pow,sq_sqrt (sqrt_nonneg _),inv_mul_le_iff₀ (sqrt_pos.mpr h₀),mul_comm] at hh
  exact hh

theorem Branch.gain_diff (h : Branch M Ω P Q X B) (hx : Available M Ω x A)
    (hy : Available M Ω y A) (hf : Factor F) (hF : F ≤ X)
    (ht : 0 < t) (hu : t ≤ 1) (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    gain F P Q x ≤ gain F P Q y + 26000*(B*A^3)*t := by
  have hb := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ hx.one (n := 3))
  have hb' := zero_le_one.trans hb
  have ht₂ := pow_le_of_le_one ht.le hu (by decide : 2 ≠ 0)
  have ht₄ := pow_le_of_le_one ht.le hu (by decide : 4 ≠ 0)
  have h₁ := h.gain_norm hy hf hF hm.le
  rw [hm,sqrt_one,mul_one] at h₁
  have h₂ : gain F P Q (x-y) ≤ 12000*(B*A^3)*t^4 := by
    have hs : √‖x-y‖ ≤ t^4 := sqrt_le_iff.mpr ⟨by positivity,by rwa [← pow_mul]⟩
    refine (h.gain_norm (hx.sub hy) hf hF (hd.trans (pow_le_one₀ ht.le hu))).trans ?_
    rw [show 1500 * (B*(2*A)^3) = 12000*(B*A^3) by ring]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+(t⁻¹)^2 by positivity)
  rw [show (1+(t⁻¹)^2)*(12000*(B*A^3)*t^4) = 12000*(B*A^3)*(t^4+t^2) by field_simp] at h₃
  have h₄ := gain_compare hf h.small h.large h.nested (h.separate hF) ht hu hn hm hd
  linarith only [h₄,h₃,mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_right hb ht.le,mul_le_mul_of_nonneg_left ht₂ hb',
    mul_le_mul_of_nonneg_left ht₄ hb',ht]

theorem Branch.charge_le (h : Branch M Ω P Q X B) (hx : Available M Ω x A)
    (hy : Available M Ω y A) (ht : 0 < t) (hu : t ≤ 1)
    (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    (chargeAt x P Q X).toReal ≤ (chargeAt y P Q X).toReal + 26000*(B*A^3)*t := by
  have he := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.charge hy hm)
  have hb := zero_le_one.trans h.one
  have ha := zero_le_one.trans hx.one
  have hp : 0 ≤ (chargeAt y P Q X).toReal + 26000*(B*A^3)*t := by positivity
  suffices hh : chargeAt x P Q X ≤
      ENNReal.ofReal ((chargeAt y P Q X).toReal + 26000*(B*A^3)*t) by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hp)
  refine chargeAt_le fun F hf hF => ENNReal.ofReal_le_ofReal ?_
  have h₁ := h.gain_diff hx hy hf hF ht hu hn hm hd
  rw [gain_unit hn,gain_unit hm] at h₁
  exact h₁.trans (add_le_add (ENNReal.ofReal_le_iff_le_toReal he |>.mp
    (change_le hf hF y P Q)) le_rfl)

theorem Branch.compare (h : Branch M Ω P Q X B) (hx : Available M Ω x A)
    (hy : Available M Ω y A) (ht : 0 < t) (hu : t ≤ 1)
    (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    |(chargeAt x P Q X).toReal - (chargeAt y P Q X).toReal| ≤ 26000*(B*A^3)*t := by
  have h₁ := h.charge_le hx hy ht hu hn hm hd
  have h₂ := h.charge_le hy hx ht hu hm hn ((norm_sub_rev y x).trans_le hd)
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A power bound in the vacuum gives a logarithmic remainder at
each fixed source. The exponential cost of one finite preparation is
paid solely on the vacuum term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Read Read.Mix
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X : VonNeumannAlgebra H} {Ω x y : H}
    {A B C D s t : ℝ} {Y : H →L[ℂ] H}

theorem vacuum_bound (h : SlitBound M Ω P Q X B) (hΩ : ‖Ω‖ = 1)
    (hp : P ≤ M) (hq : M.commutant ≤ Q) (hC : 0 ≤ C)
    (hc : chargeAt Ω P Q X ≤ ENNReal.ofReal (C * exp (-(5*s^16))))
    (hy : SlitFit M Ω x A 2 s Y) (hs : 1 ≤ s) (hh : 1/2 ≤ ‖Y Ω‖) :
    (chargeAt (direction (Y Ω)) P Q X).toReal ≤ 4*C*s⁻¹ := by
  have hu := Event.charge_le hΩ (anti hp hy.remote) (hq hy.remote) h.nested h.apart
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (hu.trans (mul_le_mul_of_nonneg_left hc bot_le))
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (by positivity)] at ht
  have hd := pow_le_pow_left₀ (norm_nonneg _) hy.norm 2
  rw [pow_two (exp (2*s^16)),← exp_add,show 2*s^16+2*s^16=4*s^16 by ring] at hd
  have ha : exp (4*s^16) * (C*exp (-(5*s^16))) ≤ C*s⁻¹ := by
    rw [mul_left_comm,← exp_add,show 4*s^16 + -(5*s^16) = -(s^16) by ring,exp_neg]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← one_div,← one_div]
    refine one_div_le_one_div_of_le (zero_lt_one.trans_le hs) ?_
    have he : s ≤ s^16 := by simpa using pow_le_pow_right₀ hs (show 1 ≤ (16:ℕ) by decide)
    linarith only [he,add_one_le_exp (s^16)]
  have hhi := ht.trans ((mul_le_mul_of_nonneg_right hd
    (show 0 ≤ C*exp (-(5*s^16)) by positivity)).trans ha)
  have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh 2
  have hl := mul_le_mul_of_nonneg_right hh' (show
    0 ≤ (chargeAt (direction (Y Ω)) P Q X).toReal from ENNReal.toReal_nonneg)
  linarith only [hl,hhi]

theorem suppressed (h : SlitBound M Ω P Q X B) (hΩ : ‖Ω‖ = 1)
    (hp : P ≤ M) (hq : M.commutant ≤ Q) (hC : 0 ≤ C)
    (hc : chargeAt Ω P Q X ≤ ENNReal.ofReal (C * exp (-(5*s^16))))
    (hx : SlitPrepared M Ω x A) (hn : ‖x‖ = 1) (hs : 1 ≤ s) (ha : 2*A ≤ s^7) :
    chargeAt x P Q X ≤ ENNReal.ofReal
      ((4*C + 26000*(B*(100000*A)^3)) * s⁻¹) := by
  let : Nontrivial H := ⟨x,0,fun he => by simp [he] at hn⟩
  obtain ⟨Y,hy⟩ := hx.at_scale s hs
  obtain ⟨hh,hd⟩ := close hy hn hs ha
  have hn' := norm_direction (show Y Ω ≠ 0 from norm_pos_iff.mp (by linarith only [hh]))
  have hu := h.charge_le (relax hx) (normalized hx hn hs hy hh)
    (inv_pos.mpr (zero_lt_one.trans_le hs)) (inv_le_one_of_one_le₀ hs) hn hn' hd
  have ht := vacuum_bound h hΩ hp hq hC hc hy hs hh
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.charge hx hn)
  rw [add_mul]
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hu.trans (add_le_add ht le_rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

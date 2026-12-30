module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Branch
import UniqueCFT.Entropy.WordUnitary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taking the inverse square root of the comparison tolerance
as the preparation scale leaves a cubic gain on the difference.
After the binary comparison, one power of the tolerance remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.SlitBound

open Real Mix
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {M P Q X F : VonNeumannAlgebra H} {Ω x y : H} {A B t : ℝ}

private theorem difference (h : SlitBound M Ω P Q X B) (hx : SlitPrepared M Ω x A)
    (hy : SlitPrepared M Ω y A) (hf : Factor F) (hF : F ≤ X)
    (ht : 0 < t) (hu : t ≤ 1) (hd : ‖x-y‖ ≤ t^8) :
    gain F P Q (x-y) ≤ 12000*(B*A^3)*t^3 := by
  have hp := sqrt_pos.mpr ht
  have hu' := sqrt_le_one.mpr hu
  have hv : (√t)⁻¹^15 * ‖x-y‖ ≤ 2*A := by
    rw [inv_pow,inv_mul_le_iff₀ (pow_pos hp 15)]
    have he : t^8 = (√t)^15 * √t := by
      rw [← pow_succ,show 15+1 = 2*8 by decide,pow_mul,sq_sqrt ht.le]
    refine hd.trans (he.trans_le (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)))
    linarith only [hu',hx.one]
  have he : (√t)^6 = t^3 := by rw [show 6 = 2*3 by decide,pow_mul,sq_sqrt ht.le]
  have hh := h.gain_scale (hx.sub hy) hf hF ((one_le_inv₀ hp).mpr hu') hv
  rw [inv_pow,he,inv_mul_le_iff₀ (pow_pos ht 3)] at hh
  exact hh.trans_eq (by ring)

theorem gain_diff (h : SlitBound M Ω P Q X B) (hx : SlitPrepared M Ω x A)
    (hy : SlitPrepared M Ω y A) (hf : Factor F) (hF : F ≤ X)
    (ht : 0 < t) (hu : t ≤ 1) (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    gain F P Q x ≤ gain F P Q y + 26000*(B*A^3)*t := by
  have hb := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ hx.one (n := 3))
  have hb' := zero_le_one.trans hb
  have ht₂ := pow_le_of_le_one ht.le hu (by decide : 2 ≠ 0)
  have ht₃ := pow_le_of_le_one ht.le hu (by decide : 3 ≠ 0)
  have h₁ := h.gain_scale hy.relax hf hF (s := 1) le_rfl (by rw [one_pow,one_mul,hm]; exact hy.one)
  rw [one_pow,one_mul] at h₁
  have h₂ := h.difference hx hy hf hF ht hu hd
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+(t⁻¹)^2 by positivity)
  rw [show (1+(t⁻¹)^2)*(12000*(B*A^3)*t^3) = 12000*(B*A^3)*(t^3+t) by field_simp] at h₃
  have h₄ := gain_compare hf h.small h.large h.nested (h.separate hF) ht hu hn hm hd
  linarith only [h₄,h₃,mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_right hb ht.le,mul_le_mul_of_nonneg_left ht₂ hb',
    mul_le_mul_of_nonneg_left ht₃ hb',ht]

theorem charge_le (h : SlitBound M Ω P Q X B) (hx : SlitPrepared M Ω x A)
    (hy : SlitPrepared M Ω y A) (ht : 0 < t) (hu : t ≤ 1)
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

theorem compare (h : SlitBound M Ω P Q X B) (hx : SlitPrepared M Ω x A)
    (hy : SlitPrepared M Ω y A) (ht : 0 < t) (hu : t ≤ 1)
    (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : ‖x-y‖ ≤ t^8) :
    |(chargeAt x P Q X).toReal - (chargeAt y P Q X).toReal| ≤ 26000*(B*A^3)*t := by
  have h₁ := h.charge_le hx hy ht hu hn hm hd
  have h₂ := h.charge_le hy hx ht hu hm hn ((norm_sub_rev y x).trans_le hd)
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem compare_local (h : SlitBound M Ω P Q X B)
    (hP : P ≤ M) (hQ : Q ≤ M ∨ M.commutant ≤ Q) (hX : X ≤ M)
    (hx : SlitPrepared M Ω x A) (hy : SlitPrepared M Ω y A) (ht : 0 < t) (hu : t ≤ 1)
    (hn : ‖x‖ = 1) (hm : ‖y‖ = 1) (hd : Align.Close M x y (t^16/8)) :
    |(chargeAt x P Q X).toReal - (chargeAt y P Q X).toReal| ≤ 26000*(B*A^3)*t := by
  obtain ⟨U,hU,he⟩ := exists_unitary hn hm (by positivity : 0 < t^16/8) hd
  have hs : ‖x-U.val y‖ ≤ t^8 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact he.trans_eq (by ring)
  rw [← charge_move hP hQ hX hm hU]
  exact h.compare hx (hy.move hU) ht hu hn ((Unitary.norm_map U y).trans hm) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.SlitBound
end

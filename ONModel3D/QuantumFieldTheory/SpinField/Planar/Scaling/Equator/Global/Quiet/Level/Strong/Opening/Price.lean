module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A comparison on the local algebra changes a charge by a small
amount. The original preparation cost is used only on the error.
The main term uses the smaller preparation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Real Read
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X : VonNeumannAlgebra H} {x y Ω : H} {C D B t d m r τ : ℝ}

theorem substitute (h : SlitBound M Ω P Q X B)
    (hp : P ≤ M) (hq : Q ≤ M ∨ M.commutant ≤ Q) (ha : X ≤ M)
    (hx : Prepares M Ω x C) (hy : Prepares M Ω y D) (hn : ‖x‖ = 1) (hm : ‖y‖ = 1)
    (hd : 0 ≤ D) (hc : D ≤ C) (ht : 0 < t) (hu : t ≤ 1)
    (he : Align.Close M x y (t^16/8)) :
    chargeAt x P Q X ≤ ENNReal.ofReal
      (1500*(B*(1+18*D)^3) + 26000*(B*(1+18*C)^3)*t) := by
  have h₁ := slit_prepared (hd.trans hc) hx
  have h₂ := slit_prepared hd hy
  have h₃ := slit_prepared (hd.trans hc) (hy.mono le_rfl hc)
  let : Nontrivial H := ⟨x,0,fun e => by simp [e] at hn⟩
  have h₄ := (abs_le.mp (h.compare_local hp hq ha h₁ h₃ ht hu hn hm he)).2
  have h₅ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.charge h₂ hm)
  have hB : 0 ≤ B := zero_le_one.trans h.one
  rw [ENNReal.toReal_ofReal (by positivity)] at h₅
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.charge h₁ hn)
  exact (ENNReal.ofReal_toReal hf).symm.le.trans
    (ENNReal.ofReal_le_ofReal (by linarith only [h₄,h₅]))

theorem comparison_power (hτ : τ < 1) :
    ∃ k : ℕ, ∀ m : ℝ, 8 ≤ m → ∀ r : ℝ, m^(-τ) ≤ r →
      1 ≤ m*r ∧ 1/(m*r)^k ≤ ((m^36)⁻¹)^16/8 := by
  have hd := sub_pos.mpr hτ
  obtain ⟨k,hk⟩ := exists_nat_gt ((577:ℝ)/(1-τ))
  refine ⟨k,fun m hm r hr => ?_⟩
  have hm' : 1 ≤ m := by linarith only [hm]
  have hp := zero_lt_one.trans_le hm'
  have hu : m^(1-τ) ≤ m*r := by
    rw [sub_eq_add_neg,rpow_add hp,rpow_one]
    exact mul_le_mul_of_nonneg_left hr hp.le
  have ha := (one_le_rpow hm' hd.le).trans hu
  have he : m^577 ≤ (m*r)^k := by
    calc
      _ = m^(577:ℝ) := by exact (Real.rpow_natCast m 577).symm
      _ ≤ m^((1-τ)*(k:ℝ)) := rpow_le_rpow_of_exponent_le hm' ((div_lt_iff₀' hd).mp hk).le
      _ = (m^(1-τ))^k := Real.rpow_mul_natCast hp.le _ _
      _ ≤ _ := pow_le_pow_left₀ (rpow_pos_of_pos hp _).le hu k
  refine ⟨ha,?_⟩
  rw [inv_pow,← pow_mul,← one_div,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ he
  rw [show (577 : ℕ) = 36*16+1 by decide,pow_succ]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem cost_power (hd : d ≤ 3) (hm : 1 ≤ m) (hc : 0 ≤ C) :
    (1 + 18 * (C * (m^d)^4))^3 ≤ (1 + 18*C)^3 * m^36 := by
  have hp := zero_le_one.trans hm
  have hu : m^d ≤ m^3 := by
    simpa using rpow_le_rpow_of_exponent_le hm hd
  have he : (m^d)^4 ≤ m^12 := by
    rw [show (12 : ℕ) = 3*4 by decide,pow_mul]
    exact pow_le_pow_left₀ (rpow_nonneg hp _) hu 4
  rw [show (36 : ℕ) = 12*3 by decide,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add (one_le_pow₀ hm)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc) (by norm_num))

def price (C : ℝ) := 27500 * (1 + 18*C)^3

theorem price_pos (hc : 0 ≤ C) : 0 < price C := by unfold price; positivity

theorem local_charge (h : SlitBound M Ω P Q X B)
    (hp : P ≤ M) (hq : Q ≤ M ∨ M.commutant ≤ Q) (ha : X ≤ M)
    (hc : 0 ≤ C) (hd : d ∈ Set.Icc (0 : ℝ) 3) (hm : 1 ≤ m)
    (hr : r ≤ 1) (hg : 1 ≤ m*r)
    (hx : Prepares M Ω x (C * (m^d)^4))
    (hy : Prepares M Ω y (C * ((m*r)^d)^4)) (hn : ‖x‖ = 1) (hn' : ‖y‖ = 1)
    (he : Align.Close M x y (((m^36)⁻¹)^16/8)) :
    chargeAt x P Q X ≤ ENNReal.ofReal (price C * B * (m*r)^36) := by
  have hm' := zero_lt_one.trans_le hm
  have hg' := zero_lt_one.trans_le hg
  have hB : 0 ≤ B := zero_le_one.trans h.one
  have hle : (m*r)^d ≤ m^d :=
    rpow_le_rpow hg'.le (mul_le_of_le_one_right hm'.le hr) hd.1
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg hg'.le d) hle 4) hc
  refine (substitute h hp hq ha hx hy hn hn' (by positivity) hs (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hm)) he).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cost_power hd.2 hg hc) hB)
    (show (0:ℝ) ≤ 1500 by norm_num)
  have h₂ : 26000 * (B * (1+18*(C*(m^d)^4))^3) * (m^36)⁻¹ ≤
      26000 * (B * (1+18*C)^3) := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < m^36)]
    rw [mul_assoc 26000,mul_assoc B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cost_power hd.2 hm hc) hB)
      (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left (one_le_pow₀ hg (n := 36))
    (show 0 ≤ B * (1+18*C)^3 by positivity)
  unfold price
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end

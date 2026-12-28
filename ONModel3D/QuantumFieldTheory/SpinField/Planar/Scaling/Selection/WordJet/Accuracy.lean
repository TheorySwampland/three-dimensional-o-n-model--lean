module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the weight of the observed coefficient after choosing the
order of the original truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

variable {k m b R K : ℕ} {t : Change} {C s : ℝ}

private theorem clip (hs : 0 < s) (hs' : s ≤ 1/100) (hk : 3 ≤ K)
    (hv : t.variation k m (s^2) ≤ s^(6*K))
    (hp : t.momentP k (6*K) ≤ (s⁻¹)^2)
    (hq : t.momentQ k m (s^2) s⁻¹ (6*K) ≤ (s⁻¹)^2) :
    t.variation k m (s^2) + t.momentP k (6*K) / (s⁻¹)^(6*K) +
      t.momentQ k m (s^2) s⁻¹ (6*K) / (s⁻¹)^(6*K) ≤ s^K * ((s^K)^4 / 3) := by
  have hu : s ≤ 1 := hs'.trans (by norm_num)
  have h₁ := hv.trans (pow_le_pow_of_le_one hs.le hu (show 5*K+1 ≤ 6*K by omega))
  have h₂ {u : ℝ} (h : u ≤ (s⁻¹)^2) : u / (s⁻¹)^(6*K) ≤ s^(5*K+1) := by
    rw [inv_pow, div_inv_eq_mul]
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hs.le _)).trans ?_
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hs.le hu (by omega)
  refine (add_le_add (add_le_add h₁ (h₂ hp)) (h₂ hq)).trans ?_
  rw [← mul_div_assoc, ← pow_mul, ← pow_add, show K+K*4 = 5*K by omega, pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hs' (pow_nonneg hs.le (5*K)), pow_nonneg hs.le (5*K)]

theorem polynomial (h : t.Second k (s^2) C) (hs : 0 < s) (hs' : s ≤ 1/100)
    (hl : (6*C)^(t.legs.card+1) * s^b ≤ 1)
    (hk : b+2*(k+R)+3 ≤ K) (hm : K ≤ m+1)
    (hv : t.variation k m (s^2) ≤ s^(6*K))
    (hp : t.momentP k (6*K) ≤ (s⁻¹)^2)
    (hq : t.momentQ k m (s^2) s⁻¹ (6*K) ≤ (s⁻¹)^2)
    (hp' : t.momentP k (4*k) ≤ (s⁻¹)^2)
    (hq' : t.momentQ k m (s^2) s⁻¹ (4*m) ≤ (s⁻¹)^2) :
    |t.actual k - t.translated m k| ≤ (m+86:ℝ) * (s^2)^R := by
  have hu : s ≤ 1 := hs'.trans (by norm_num)
  have hr := (one_le_inv₀ hs).mpr hu
  have har : s^2 * s⁻¹ ≤ 1 := by rw [sq, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]; exact hu
  have hh : ((s⁻¹)⁻¹)^(m+1) ≤ s^K := by
    rw [inv_inv]
    exact pow_le_pow_of_le_one hs.le hu hm
  have hsmall : s^K ≤ 1/16 := by
    have h₁ := pow_le_pow_of_le_one hs.le hu (show 1 ≤ K by omega)
    rw [pow_one] at h₁
    exact h₁.trans (hs'.trans (by norm_num))
  have hδ : 84*s^K*s⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    have h₁ := pow_le_pow_of_le_one hs.le hu (show 2 ≤ K by omega)
    nlinarith only [h₁, mul_le_mul_of_nonneg_right hs' hs.le, hs.le]
  have hr' := pow_le_pow_right₀ hr (by decide : 2 ≤ 4)
  have h₀ := bound h (sq_nonneg _) (pow_le_one₀ hs.le hu) hr har hh hsmall hδ
    (pow_nonneg hs.le K) (inv_nonneg.mpr hs.le) (show 0 < 6*K by omega)
    (clip hs hs' (by omega) hv hp hq) (hp'.trans hr') (hq'.trans hr')
  have hc := h.one
  have hc' := zero_le_one.trans hc
  have h₁ : s^K * s⁻¹ * (6*C)^(t.legs.card+1) ≤ (s^2)^k * (s^2)^R := by
    rw [← pow_add, ← pow_mul, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm (s^K)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hu
      (show b+2*(k+R)+1 ≤ K by omega)) (by positivity)).trans ?_
    rw [pow_succ s (b+2*(k+R)), pow_add s b, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hl) hs.le
  have h₂ : s^K * s⁻¹ * (2*C)^(t.legs.card+1) ≤ (s^2)^k * (s^2)^R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 2*C)
      (show 2*C ≤ 6*C by linarith only [hc]) _) (by positivity)).trans h₁
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hs 2) k)
  refine h₀.trans ?_
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (m+2:ℝ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

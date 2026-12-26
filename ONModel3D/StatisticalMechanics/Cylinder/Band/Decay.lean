module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Read
import Mathlib.Tactic

/-! Taking the root of the replicated moment. The common heat cost is
spent only once, and each time difference contributes exponential decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Real

variable {N L : ℕ+} {β δ C r : ℝ} {k a d : ℕ}

def threshold (δ : ℝ) : ℝ := ((4*δ) * exp (-1))^2 / exp 1

theorem rate (hc : 1 ≤ C) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ C * r ≤ 1 ∧ C * r ≤ threshold δ := by
  have ht : 0 < threshold δ := by unfold threshold; positivity
  have hC : 0 < C := zero_lt_one.trans_le hc
  refine ⟨min 1 (threshold δ) / C,by positivity,?_⟩
  rw [mul_div_cancel₀ _ hC.ne']
  exact ⟨min_le_left _ _,min_le_right _ _⟩

theorem power_estimate {B E : ℝ} (h : E ≤ ((a*k:ℕ):ℝ))
    (hB : 0 ≤ B) (hb : B ≤ threshold δ) :
    exp E * B^(a*k) ≤ ((4*δ)^k * exp (-(k:ℝ)))^(2*a) := by
  have hh : exp E ≤ exp 1 ^ (a*k) := by
    rw [← exp_natCast_mul,mul_one]
    exact exp_le_exp.mpr h
  calc
    _ ≤ exp 1 ^ (a*k) * (threshold δ)^(a*k) :=
      mul_le_mul hh (pow_le_pow_left₀ hB hb _) (pow_nonneg hB _) (pow_nonneg (exp_pos 1).le _)
    _ = _ := by
      rw [← mul_pow,threshold,mul_div_cancel₀ _ (exp_pos _).ne',
        ← pow_mul,show 2*(a*k) = k*(2*a) by ring,pow_mul,mul_pow,← exp_natCast_mul,mul_neg_one]

theorem common_cost (hr : 0 < r) (ha : L.val ≤ 64*a*d)
    (hk : r * d ≤ 2 * (k:ℝ)) : r / 128 * L.val ≤ ((a*k:ℕ) : ℝ) := by
  have h₁ : (L.val:ℝ) ≤ 64*a*d := by exact_mod_cast ha
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) a)]

theorem scaled_moment (hβ : 0 ≤ β) (hL : Even L.val) (hc : 1 ≤ C)
    (hr : 0 < r) (hδ : 0 < δ) (hth : C * r ≤ threshold δ)
    (hd : 0 < d) (hk : 0 < k) (hkd : (k:ℝ) ≤ r*d) (hdk : r*d ≤ 2*(k:ℝ))
    (ha : L.val ≤ 64*a*d) (ha' : 2*a*d < L.val) (i : Fin N)
    (h : high L β i k d a ^ 2 ≤ exp (r / 128 * L.val) * (C * k / (d:ℝ))^(a*k)) :
    moment L β i k d ≤ (4*δ)^k * exp (-(k:ℝ)) := by
  have hp : 0 < a := by
    have := L.pos
    by_contra! hn
    have he : 64*a*d = 0 := by simp [show a = 0 by omega]
    omega
  have hb : C * k / (d:ℝ) ≤ threshold δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
    exact (mul_le_mul_of_nonneg_left hkd (zero_le_one.trans hc)).trans
      ((mul_assoc C r _).symm.le.trans (mul_le_mul_of_nonneg_right hth (Nat.cast_nonneg _)))
  have hn := moment_nonneg hβ hL hk i
    (show d ≤ L.val from (Nat.le_mul_of_pos_left d (by omega : 0 < 2*a)).trans ha'.le)
  apply le_of_pow_le_pow_left₀ (show 2*a ≠ 0 by omega) (by positivity)
  refine le_trans ?_ (h.trans (power_estimate (common_cost hr ha hdk) (by positivity) hb))
  rw [Nat.mul_comm 2 a,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hn _) (moment_power hβ hL hk i ha'.le) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end

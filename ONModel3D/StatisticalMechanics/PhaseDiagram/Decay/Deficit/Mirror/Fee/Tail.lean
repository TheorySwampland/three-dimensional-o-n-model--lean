module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Bound

/-! A polynomial clipping threshold makes the terminal tails smaller than the saved powers from the spare labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee

open Finset

variable {n d m J a : ℕ} {b X Z ε c L Y ρ : ℝ}

def remainder (n d : ℕ) := ((n:ℝ)^(500*d))⁻¹

theorem remainder_nonneg (n d : ℕ) : 0 ≤ remainder n d := by unfold remainder; positivity

theorem cut_level (hn : 2000 ≤ (n:ℝ)) (hd : d ≤ n) :
    (1 + ((n^3:ℕ):ℝ)) * (2*d:ℕ) * 3 ≤ (n:ℝ)^6 := by
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have h₁ : 1 + (n:ℝ)^3 ≤ 2*n^3 := by linarith [one_le_pow₀ (n := 3) hn']
  have h₂ : 12 ≤ (n:ℝ)^2 := by nlinarith
  push_cast
  calc
    _ ≤ (2*(n:ℝ)^3) * (2*n) * 3 := by gcongr
    _ = 12 * (n:ℝ)^4 := by ring
    _ ≤ (n:ℝ)^2 * n^4 := by gcongr
    _ = _ := by ring

theorem exp_cut (hn : 2000 ≤ (n:ℝ)) (hd : d ≤ n) :
    (n:ℝ)^(2+500*d) ≤ Real.exp ((n:ℝ)^3 / 2) := by
  have h₁ : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  have h₂ : 2 + 500 * (d:ℝ) ≤ (n:ℝ)^2 / 2 := by
    have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
    nlinarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ _).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  exact (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans_eq (by ring)

theorem tail_le (hn : 2000 ≤ (n:ℝ)) (hd : d ≤ n) (hm : m ≤ n) :
    m * Finish.tail (n^3) ≤ remainder n d := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have h₁ : 2 * (m:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  rw [Finish.tail, remainder, Nat.cast_pow, neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (m:ℝ)]
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    (by rw [← pow_add]; exact exp_cut hn hd)

theorem fee_le (hn : 2000 ≤ (n:ℝ)) (hd : d ≤ n) (hm : m ≤ n) (hb : 0 ≤ b) (hx : 0 ≤ X) :
    Finish.fee (2*d) m (n^3) ((n:ℝ)^6) b X ≤
      (n:ℝ)^(10*m) * (X + b * remainder n d) := by
  have ht := Finish.tail_pos (n^3)
  have h₁ : ((2*d:ℕ):ℝ) ≤ (n:ℝ)^2 := by
    have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
    push_cast
    nlinarith
  have h₂ : ((2*d:ℕ):ℝ)^2 * (n:ℝ)^6 ≤ (n:ℝ)^10 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2)
      (by positivity)).trans_eq (by ring)
  rw [Finish.fee, pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ _)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_le hn hd hm) hb)) (by positivity) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee
end

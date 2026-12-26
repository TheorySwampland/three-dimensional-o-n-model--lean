module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Reduce

/-! Absorption of the absolute estimate when exceptions are numerous or the cell exponent is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

variable {X C C' δ δ' P P' η : ℝ} {m t : ℕ}

theorem rare_mono (hX : 1 ≤ X) (hC : C ≤ C') (hd : δ' ≤ δ) (m : ℕ) :
    rare C δ X m ≤ rare C' δ' X m := by
  have hx := zero_lt_one.trans_le hX
  unfold rare
  split
  · have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hm hC)
      (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg hd)) (by positivity) (by positivity)
  · exact le_rfl

theorem allowance_mono (hX : 1 ≤ X) (hC : C ≤ C') (hd : δ' ≤ δ) (hP : 1 ≤ P) (hp : P ≤ P')
    (he : 0 ≤ ε + η) (m t : ℕ) :
    allowance C δ X (P * X^(C*(ε+η))) (X^C) m t ≤
      allowance C' δ' X (P' * X^(C'*(ε+η))) (X^C') m t := by
  have hx := zero_lt_one.trans_le hX
  have hp' := hP.trans hp
  have hr : 0 ≤ rare C δ X m := by unfold rare; split <;> positivity
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (mul_le_mul hp (Real.rpow_le_rpow_of_exponent_le hX
      (mul_le_mul_of_nonneg_right hC he)) (by positivity) (by positivity))
      (rare_mono hX hC hd m) hr (by positivity)) _)
    (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hX hC) _)
    (by positivity) (pow_nonneg (mul_nonneg (by positivity) (hr.trans (rare_mono hX hC hd m))) _)

theorem rare_lower (hX : 1 ≤ X) (hC : 0 ≤ C) (hd : 0 ≤ δ) (m : ℕ) :
    X^(-δ) ≤ rare C δ X m := by
  have hx := zero_lt_one.trans_le hX
  unfold rare
  split
  · have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hm hC)
  · simpa using Real.rpow_le_rpow_of_exponent_le hX (show -δ ≤ 0 by linarith)

theorem allowance_lower (hX : 1 ≤ X) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hP : 1 ≤ P)
    (m t : ℕ) :
    P^m * X^((C*(ε+η)-δ)*m + C*t) ≤ allowance C δ X (P * X^(C*(ε+η))) (X^C) m t := by
  have hx := zero_lt_one.trans_le hX
  rw [Real.rpow_add hx, Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le,
    sub_eq_add_neg, Real.rpow_add hx (C*(ε+η)), ← mul_assoc, ← mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (rare_lower hX hC hd m)
      (by positivity)) _) (by positivity)

theorem threshold (hs : s ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hδ : δ ≤ 1) (hC : 8000000 ≤ C) (hCs : 8000 ≤ C * s)
    (h : s ≤ ε ∨ m ≤ 1000*t) :
    exponent s ε η * m + (t:ℝ) ≤ (C*(ε+η)-δ)*m + C*t := by
  have hu : exponent s ε η + δ ≤ 7999 := by unfold exponent; linarith
  have ht : (t:ℝ) ≤ C*t := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  rcases h with h | h
  · have h₁ : exponent s ε η ≤ C*(ε+η)-δ := by
      linarith [mul_le_mul_of_nonneg_left (show s ≤ ε + η by linarith) (by linarith : 0 ≤ C)]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) ht
  · have hm : (m:ℝ) ≤ 1000*t := by exact_mod_cast h
    have h₁ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)
    have hv := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) t)
    have hc : 0 ≤ C*(ε+η)*m := by positivity
    linarith

theorem absorb (hX : 1 ≤ X) (hs : s ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hd : 0 ≤ δ) (hδ : δ ≤ 1) (hC : 8000000 ≤ C)
    (hCs : 8000 ≤ C*s) (hP : 1 ≤ P) (h : s ≤ ε ∨ m ≤ 1000*t) :
    (P * X^(exponent s ε η))^m * X^t ≤ allowance C δ X (P * X^(C*(ε+η))) (X^C) m t := by
  have hx := zero_lt_one.trans_le hX
  rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast X t, ← Real.rpow_add hx]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX
    (threshold hs he he' hη hη' hδ hC hCs h)) (by positivity)).trans
      (allowance_lower hX (by linarith) hd hP _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end

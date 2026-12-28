module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Indicator

/-! Deterministic comparison for a nested pair of window families.
At a prefix, count completed small windows among the large windows
entered so far. Each new large window can increase the cube of this
count by at most three times the square of the current rank. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def number (S : V → Finset V) (P : Finset V) : ℝ := (reached S P).card

def fee (S : V → Finset V) (C δ : ℝ) (z : V) : Reward V :=
  C • located (S z) + δ • 1

def balance (B S : V → Finset V) (C δ : ℝ) (P : Finset V) : Reward V :=
  fun T y => (∑ z ∈ reached S P, seen B z T y) ^ 3 -
    3 * number S T ^ 2 * ∑ z ∈ reached S P, fee S C δ z T y

variable {S B : V → Finset V} {C δ : ℝ}

theorem number_nonneg (S : V → Finset V) (P : Finset V) : 0 ≤ number S P :=
  Nat.cast_nonneg _

theorem number_mono (S : V → Finset V) {P T : Finset V} (h : P ⊆ T) :
    number S P ≤ number S T :=
  Nat.cast_le.mpr (Finset.card_le_card (reached_mono S h))

omit [Fintype V] in
theorem fee_apply (S : V → Finset V) (C δ : ℝ) (z : V) (T : Finset V) (y : V) :
    fee S C δ z T y = C * (if y ∈ S z then 1 else 0) + δ := by
  simp [fee,located]

omit [Fintype V] in
theorem fee_nonneg (S : V → Finset V) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (z : V) (T : Finset V) (y : V) : 0 ≤ fee S C δ z T y := by
  rw [fee_apply]
  exact add_nonneg (mul_nonneg hC (ite_nonneg zero_le_one le_rfl)) hδ

theorem seen_le (B S : V → Finset V) (P T : Finset V) (y : V) :
    (∑ z ∈ reached S P, seen B z T y) ≤ number S P := by
  have h (z : V) : seen B z T y ≤ 1 := by unfold seen; split <;> simp
  simpa [number] using Finset.sum_le_sum (s := reached S P) fun z _ => h z

theorem cube_inc {a d n : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h : d + a ≤ n) :
    (d+a)^3 - a^3 ≤ 3 * n^2 * d := by
  have h₁ := mul_nonneg (sq_nonneg d) (show 0 ≤ 2*d+3*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hd ha) h 2) hd
  linarith only [h₁,h₂]

theorem balance_inc (hC : 0 ≤ C) (hδ : 0 ≤ δ) {P Q T : Finset V}
    (hp : P ⊆ Q) (hq : Q ⊆ T) (y : V) :
    balance B S C δ Q T y - balance B S C δ P T y ≤
      ((3 * number S Q ^ 2) •
        ∑ z ∈ reached S Q \ reached S P, (seen B z - fee S C δ z) : Reward V) T y := by
  let U := reached S Q \ reached S P
  have hs := reached_mono S hp
  have he₁ := Finset.sum_sdiff hs (f := fun z => seen B z T y)
  have he₂ := Finset.sum_sdiff hs (f := fun z => fee S C δ z T y)
  have h₁ := cube_inc (Finset.sum_nonneg (s := reached S P) (f := fun z => seen B z T y)
    (fun _ _ => ite_nonneg zero_le_one le_rfl))
    (Finset.sum_nonneg (s := U) (f := fun z => seen B z T y)
      (fun _ _ => ite_nonneg zero_le_one le_rfl)) (he₁.trans_le (seen_le B S Q T y))
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (number_nonneg S Q) (number_mono S hq) 2)
    (Finset.sum_nonneg (s := U) (fun z _ => fee_nonneg S hC hδ z T y))
  simp only [balance,Pi.smul_apply,Finset.sum_apply,Pi.sub_apply,smul_eq_mul,
    Finset.sum_sub_distrib]
  rw [← he₁,← he₂]
  unfold U at h₁ h₂
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end

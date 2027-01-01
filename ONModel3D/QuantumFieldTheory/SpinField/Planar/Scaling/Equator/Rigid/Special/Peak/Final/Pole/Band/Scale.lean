module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Interpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Overlapping dyadic curvature windows preserve a seven-quarter power after a sixteenth-power radius cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band

open Real Set

variable {a b C K s : ℝ} {n m j : ℕ} {f : ℝ → ℝ}

def base (n : ℕ) := (1/2:ℝ)^(80*n)
def small (n : ℕ) := (1/2:ℝ)^(80*n+160)
def error (n : ℕ) := (1/2:ℝ)^(140*n)
def drift (n : ℕ) := (1/2:ℝ)^(60*n)

def Fits (f : ℝ → ℝ) (K : ℝ) (n : ℕ) (a b : ℝ) :=
  ∀ s ∈ Icc (small n) (base n), |f s - (a+b*s)| ≤ K * error n

theorem base_pos (n : ℕ) : 0 < base n := by unfold base; positivity
theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity
theorem error_pos (n : ℕ) : 0 < error n := by unfold error; positivity
theorem drift_pos (n : ℕ) : 0 < drift n := by unfold drift; positivity

theorem decay (p : ℕ) : Antitone fun n : ℕ => (1/2:ℝ)^(p*n) :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ h)

theorem base_le (n : ℕ) : base n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem error_le (n : ℕ) : error n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem drift_le (n : ℕ) : drift n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem error_eq (n : ℕ) : error n = drift n * base n := by
  rw [error,drift,base,← pow_add,show 60*n+80*n=140*n by omega]

theorem step (n : ℕ) : base n = base (n+1) * 2^80 := by
  unfold base
  rw [mul_add,mul_one,pow_add,mul_assoc,← mul_pow]
  norm_num

theorem overlap (n : ℕ) : Icc (base (n+1)/2) (base (n+1)) ⊆
    Icc (small n) (base n) ∩ Icc (small (n+1)) (base (n+1)) := by
  have h₁ : small n ≤ base (n+1)/2 := by
    rw [base,small,show (1/2:ℝ)^(80*(n+1))/2 = (1/2:ℝ)^(80*(n+1)+1) by rw [pow_succ]; ring]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₂ : small (n+1) ≤ small n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact fun _ h => ⟨⟨h₁.trans h.1,h.2.trans (decay 80 (Nat.le_succ _))⟩,
    ⟨h₂.trans (h₁.trans h.1),h.2⟩⟩

theorem soften (hK : 0 < K) (h : ∀ s ∈ Icc (small n) (base n),
    |f s - (a+b*s)| ≤ K*((2:ℝ)^n)^16*s^2) : Fits f K n a b := by
  intro s hs
  have he : ((2:ℝ)^n)^16 * base n ^ 2 = (1/2:ℝ)^(144*n) := by
    rw [base,← pow_mul,← pow_mul,show 80*n*2 = n*16+144*n by omega,pow_add,← mul_assoc,← mul_pow]
    norm_num
  exact (h s hs).trans (by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      ((small_pos n).le.trans hs.1) hs.2 2) (by positivity)).trans ?_
    rw [he,error]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band
end

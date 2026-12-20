module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Choose
import Mathlib.Tactic.LinearCombination

/-! One step of discrete degree reduction. The ratio estimates are
written after multiplication by the two positive interior values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

structure Discrete (m : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ j, j ≤ m → 0 ≤ w j
  adjacent : Adjacent m w
  interval : ∀ i j k, i ≤ j → j ≤ k → k ≤ m → 0 < w i → 0 < w k → 0 < w j

def lower (n : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  (((n : ℝ) + 1 - j) * w j + ((j : ℝ) + 1) * w (j+1)) / (n+1 : ℝ)

theorem lower_step {a p q d A B : ℝ}
    (ha : 0 ≤ a) (hp : 0 < p) (hq : 0 < q)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hl : q*a ≤ p^2) (hr : d*p ≤ q^2) :
    ((A-1)*q+(B+2)*d) * ((A+1)*a+B*p) ≤ (A*p+(B+1)*q)^2 := by
  have hA' : 0 ≤ A+1 := by linarith
  have hB' : 0 ≤ B+2 := by linarith
  have h₁ : q * ((A+1)*a+B*p) ≤ p * ((A+1)*p+B*q) := by
    linear_combination (A+1) * hl
  have h₂ : p * ((A-1)*q+(B+2)*d) ≤ q * ((A-1)*p+(B+2)*q) := by
    linear_combination (B+2) * hr
  have hn : 0 ≤ A-1 := sub_nonneg.mpr hA
  have h := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  apply (mul_le_mul_iff_right₀ (mul_pos hp hq)).mp
  linear_combination h + (p*q) * sq_nonneg (p-q)

variable {n j : ℕ} {w : ℕ → ℝ}

theorem lower_left_pos (h : j ≤ n) : 0 < (n : ℝ) + 1 - j := by
  have he : (j : ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem Discrete.lower_nonneg (hw : Discrete (n+1) w) (h : j ≤ n) : 0 ≤ lower n w j :=
  div_nonneg (add_nonneg (mul_nonneg (lower_left_pos h).le (hw.nonneg j (by omega)))
    (mul_nonneg (by positivity) (hw.nonneg (j+1) (by omega)))) (by positivity)

theorem Discrete.lower_pos (hw : Discrete (n+1) w) (h : j ≤ n) :
    0 < lower n w j ↔ ∃ i, j ≤ i ∧ i ≤ j+1 ∧ 0 < w i := by
  rw [lower,div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro hp
    by_cases hl : 0 < w j
    · exact ⟨j,le_rfl,by omega,hl⟩
    have he := le_antisymm (not_lt.mp hl) (hw.nonneg j (by omega))
    rw [he,mul_zero,zero_add] at hp
    exact ⟨j+1,by omega,le_rfl,(mul_pos_iff_of_pos_left (by positivity)).mp hp⟩
  · rintro ⟨i,h1,h2,hp⟩
    rcases show i = j ∨ i = j+1 by omega with rfl|rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (lower_left_pos h) hp)
        (mul_nonneg (by positivity) (hw.nonneg _ (by omega)))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (lower_left_pos h).le (hw.nonneg _ (by omega))) (mul_pos (by positivity) hp)

theorem Discrete.lower_adjacent (hw : Discrete (n+1) w) : Adjacent n (lower n w) := by
  intro j hj
  by_cases h : 0 < lower n w (j+2) * lower n w j
  · have hp := pos_of_mul_pos_left h (hw.lower_nonneg (by omega))
    have hq := pos_of_mul_pos_right h (hw.lower_nonneg hj)
    obtain ⟨i,hij,hji,hi⟩ := (hw.lower_pos (by omega)).mp hq
    obtain ⟨k,hjk,hkj,hk⟩ := (hw.lower_pos hj).mp hp
    have h₁ := hw.interval i (j+1) k (by omega) (by omega) (by omega) hi hk
    have h₂ := hw.interval i (j+2) k (by omega) (by omega) (by omega) hi hk
    have hl : 1 ≤ (n : ℝ) - j := by
      have he : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
      linarith
    have step := lower_step (hw.nonneg j (by omega)) h₁ h₂
      hl (show 0 ≤ (j : ℝ)+1 by positivity) (hw.adjacent _ (by omega)) (hw.adjacent (j+1) (by omega))
    unfold lower
    rw [div_mul_div_comm,div_pow,sq ((n : ℝ)+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert step using 1 <;> push_cast <;> ring
  · exact (not_lt.mp h).trans (sq_nonneg _)

theorem Discrete.lower (hw : Discrete (n+1) w) : Discrete n (lower n w) := by
  refine ⟨fun _ h => hw.lower_nonneg h,hw.lower_adjacent,?_⟩
  intro i j k hij hjk hk hi hk'
  rcases hij.eq_or_lt with rfl|hij
  · exact hi
  obtain ⟨s,_,hs,hs'⟩ := (hw.lower_pos (by omega)).mp hi
  obtain ⟨t,ht,ht',ht''⟩ := (hw.lower_pos hk).mp hk'
  exact (hw.lower_pos (by omega)).mpr ⟨j,le_rfl,by omega,
    hw.interval s j t (by omega) (by omega) (by omega) hs' ht''⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end

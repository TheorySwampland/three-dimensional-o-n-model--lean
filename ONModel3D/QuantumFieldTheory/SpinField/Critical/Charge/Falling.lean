module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Descent

/-! The binomial ratio as a product of falling factorials. The zero
extension permits a single sampling grid for all output coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {m n j k : ℕ}

theorem choose_falling_identity (hj : j ≤ n) (hk : k ≤ m) :
    m.choose k * (n+m).descFactorial n = (n+m).choose (j+k) * (j+k).descFactorial j *
      (n+m-(j+k)).descFactorial (n-j) := by
  have h₁ := Nat.factorial_mul_descFactorial (show n ≤ n+m by omega)
  rw [show n+m-n=m by omega] at h₁
  have h₂ := Nat.factorial_mul_descFactorial (show j ≤ j+k by omega)
  rw [show j+k-j=k by omega] at h₂
  have h₃ := Nat.factorial_mul_descFactorial (show n-j ≤ n+m-(j+k) by omega)
  rw [show n+m-(j+k)-(n-j)=m-k by omega] at h₃
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
  calc
    _ = m.choose k * (m.factorial * (n+m).descFactorial n) := by ring
    _ = m.choose k * ((n+m).choose (j+k) * (j+k).factorial * (n+m-(j+k)).factorial) := by
      rw [h₁,Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = (m.choose k * k.factorial * (m-k).factorial) *
        ((n+m).choose (j+k) * (j+k).descFactorial j * (n+m-(j+k)).descFactorial (n-j)) := by
      rw [← h₂,← h₃]
      ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hk]

def fallingBasis (n j N l : ℕ) : ℝ :=
  (l.descFactorial j : ℝ) * (N-l).descFactorial (n-j) / N.descFactorial n

theorem fallingBasis_add (hj : j ≤ n) (hk : k ≤ m) :
    fallingBasis n j (n+m) (j+k) =
      (m.choose k : ℝ) / ((n+m).choose (j+k) : ℝ) := by
  have ha : 0 < ((n+m).descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hb : 0 < ((n+m).choose (j+k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [fallingBasis,div_eq_div_iff ha.ne' hb.ne',mul_comm _ ((n+m).choose (j+k) : ℝ),
    ← mul_assoc]
  exact_mod_cast (choose_falling_identity hj hk).symm

theorem fallingBasis_outside {l : ℕ} (hl : l ≤ n+m) (h : l < j ∨ j+m < l) :
    fallingBasis n j (n+m) l = 0 := by
  rcases h with h|h
  · simp [fallingBasis,Nat.descFactorial_eq_zero_iff_lt.mpr h]
  · have he : n+m-l < n-j := by omega
    simp [fallingBasis,Nat.descFactorial_eq_zero_iff_lt.mpr he]

theorem reducedSample_sum (hj : j ≤ n) (m : ℕ) (w : ℕ → ℝ) :
    reducedSample n m w j =
      (∑ l ∈ Finset.range (n+m+1), fallingBasis n j (n+m) l * w l) / ((n+m : ℕ)+1 : ℝ) := by
  rw [reducedSample,descend]
  congr 1
  refine Eq.trans (b := ∑ l ∈ Finset.range (n+m+1) with j ≤ l ∧ l ≤ j+m,
    fallingBasis n j (n+m) l * w l) ?_ ?_
  · refine Finset.sum_bij' (fun k _ => j+k) (fun l _ => l-j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range,Finset.mem_filter] at *
      omega
    · intro l hl
      simp only [Finset.mem_range,Finset.mem_filter] at *
      omega
    · intro k _
      omega
    · intro l hl
      simp only [Finset.mem_filter] at hl
      omega
    · intro k hk
      have h : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [fallingBasis_add hj h]
      ring
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l hl h
    simp only [Finset.mem_filter,hl,true_and] at h
    rw [fallingBasis_outside (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) (by omega),zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end

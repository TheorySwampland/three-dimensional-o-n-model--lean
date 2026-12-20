module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Binary

/-! The reduced two-group determinant is exactly the adjacent
log-concavity inequality for the binomially weighted coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

def binWeight (m : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ := (m.choose j : ℝ) * b j

def Adjacent (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ j, j+2 ≤ m → a (j+2) * a j ≤ (a (j+1))^2

def SiteWeights (m : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ j, j ≤ m → 0 < b j) ∧ Adjacent m (binWeight m b)

theorem choose_ratio {m j : ℕ} (hj : j + 2 ≤ m) :
    ((m.choose (j+1) : ℝ) * (((m-j : ℕ) : ℝ)-1) / ((j+2 : ℕ) : ℝ) =
      (m.choose (j+2) : ℝ)) ∧
    ((m.choose (j+1) : ℝ) * (((j+2 : ℕ) : ℝ)-1) / ((m-j : ℕ) : ℝ) =
      (m.choose j : ℝ)) := by
  constructor
  · rw [div_eq_iff (show ((j+2 : ℕ) : ℝ) ≠ 0 by positivity)]
    have he : (((m-j : ℕ) : ℝ)-1) = ((m-(j+1) : ℕ) : ℝ) := by
      rw [show m-(j+1) = (m-j)-1 by omega,Nat.cast_sub (show 1 ≤ m-j by omega),Nat.cast_one]
    rw [he]
    exact_mod_cast (Nat.choose_succ_right_eq m (j+1)).symm
  · rw [div_eq_iff (show ((m-j : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show m-j ≠ 0 by omega))]
    have he : (((j+2 : ℕ) : ℝ)-1) = ((j+1 : ℕ) : ℝ) := by push_cast; ring
    rw [he]
    exact_mod_cast Nat.choose_succ_right_eq m j

theorem Adjacent.reduced_le {m j : ℕ} {b : ℕ → ℝ} (hw : Adjacent m (binWeight m b))
    (hj : j+2 ≤ m) : reduced (b (j+2)) (m-j) * reduced (b j) (j+2) ≤ (b (j+1))^2 := by
  have hk : 0 < (m.choose (j+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨h1,h2⟩ := choose_ratio hj
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hk)).mp
  rw [← mul_pow]
  refine le_trans (le_of_eq ?_) (hw j hj)
  unfold binWeight reduced
  rw [← h1,← h2]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end

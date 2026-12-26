module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Factor

/-! One-step square-sum control after testing the increment on a matrix of bounded trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset


variable {R C T : Type} [Fintype R] [Fintype C] [Fintype T]
  {M N : Matrix R C ℝ} {S S' : ℝ}

/-- A bound on the increment tested against an arbitrary right factor. -/
def Jump (N : Matrix R C ℝ) (S : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (X : Matrix C J ℝ) (r b : ℝ), 1 ≤ r → 1 ≤ b →
    total X ≤ r → Op X b → total (N * X) ≤ b^2 * r^(99/200:ℝ) * S

theorem Jump.mono (h : Jump N S) (hle : S ≤ S') : Jump N S' := by
  intro J _ X r b hr hb ht ho
  exact (h X r b hr hb ht ho).trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem jump_of_total (h : total N ≤ S) : Jump N S := by
  intro J _ X r b hr hb _ ho
  refine (total_mul_right (ho.transpose (by positivity)) N).trans ?_
  have h1 : b ≤ b^2 := by nlinarith
  have h2 : 1 ≤ r^(99/200:ℝ) := Real.one_le_rpow hr (by norm_num)
  exact mul_le_mul (h1.trans (le_mul_of_one_le_right (sq_nonneg b) h2)) h
    (total_nonneg _) (by positivity)

theorem Jump.zero (h : 0 ≤ S) : Jump (0 : Matrix R C ℝ) S :=
  jump_of_total (by simpa [total] using h)

theorem Jump.add (h : Jump M S) (h' : Jump N S') : Jump (M+N) (2*S+2*S') := by
  intro J _ X r b hr hb ht ho
  rw [Matrix.add_mul]
  have hv : total (M * X + N * X) ≤ 2 * total (M * X) + 2 * total (N * X) := by
    simp only [total, mul_sum, ← sum_add_distrib, Matrix.add_apply]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      nlinarith [sq_nonneg ((M * X) i j - (N * X) i j)]
  linarith [h X r b hr hb ht ho, h' X r b hr hb ht ho]

theorem jump_pair [DecidableEq R] [DecidableEq C] (U : Matrix T R ℝ) (V : Matrix T C ℝ) :
    Jump (Uᵀ * V) (16 * (Schatten.norm 7 U * Schatten.norm 8 V)^2) := by
  intro J _ X r b hr hb ht ho
  have hf : Removal (fun Y : Matrix T R ℝ => Y) b :=
    ⟨fun _ _ => rfl, fun _ _ hB h => h.mono (le_mul_of_one_le_left hB hb), fun _ => le_rfl⟩
  have hg : Restriction (fun Y : Matrix T C ℝ => Y * X) X b :=
    ⟨fun _ _ => Matrix.add_mul _ _ _, fun _ _ hB h => by
      rw [mul_comm b]
      exact h.mul hB ho, fun _ => le_rfl⟩
  rw [Matrix.mul_assoc]
  exact (total_seven_eight hf hg hb hr ht (ho.transpose (by positivity)) U V).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end

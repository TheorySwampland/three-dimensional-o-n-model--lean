module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Operator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Cut

/-! The adapted variation cost of two square-summable low factors. Each observation can be
charged with the actual norm of the current matrix. See positive/insert.md, rough estimate
for the product in (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b b' n : ℕ} [Fintype O]
  [Fintype C] [DecidableEq C]

theorem norm_oneRow (f : (Fin b → V) → ℝ) : norm 4 (oneRow f) = length f := by
  rw [← Schatten.norm_transpose (by norm_num : (1:ℝ) ≤ 4)]
  exact norm_column f

theorem length_sq {W : Type} [Fintype W] (f : W → ℝ) :
    length f ^ 2 = ∑ w, f w ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- A single observation row. -/
def mass (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (o : O) : ℝ := length (K o) * length (L o) * norm 4 (G o)

/-- The sum of the observation costs at one time. -/
def density (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (j : ℕ) : ℝ := ∑ o with time o = j, mass K L G o

omit [Fintype O] [DecidableEq V] in
theorem mass_nonneg (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (o : O) : 0 ≤ mass K L G o :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _ _)

omit [DecidableEq V] in
theorem density_nonneg (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (j : ℕ) : 0 ≤ density time K L G j :=
  sum_nonneg fun o _ => mass_nonneg K L G o

omit [DecidableEq V] in
theorem sum_density (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (J : Finset ℕ) :
    ∑ j ∈ J, density time K L G j = ∑ o with time o ∈ J, mass K L G o := by
  simp only [density,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem sum_density_le (time : O → ℕ) {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ}
    {G : O → Matrix (Old V n) C ℝ} {α β B : ℝ} (hK : norm 2 K ≤ α) (hL : norm 2 L ≤ β)
    (hB : 0 ≤ B) (hG : ∀ o, norm 4 (G o) ≤ B) (J : Finset ℕ) :
    ∑ j ∈ J, density time K L G j ≤ α * β * B := by
  have hα := (norm_nonneg 2 K).trans hK
  have h₁ : ∑ o, length (K o) * length (L o) ≤ norm 2 K * norm 2 L := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _ _) (norm_nonneg _ _)) ?_
    rw [mul_pow,norm_two_sq,norm_two_sq]
    simpa only [length_sq] using sum_mul_sq_le_sq_mul_sq univ (fun o => length (K o)) (fun o => length (L o))
  rw [sum_density]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ univ)
    (fun o _ _ => mass_nonneg K L G o)).trans ?_
  have h₂ := h₁.trans (mul_le_mul hK hL (norm_nonneg _ _) hα)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hB)
  rw [sum_mul]
  exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hG o)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Charging the unrestricted product by rows avoids using a future bound in an adapted
clock. The probability cost of the uniform bound is incurred only in `sum_density_le`. -/
theorem cost_twin_density (time : O → ℕ) (K : Matrix O (Fin b → V) ℝ) (L : Matrix O (Fin b' → V) ℝ)
    (G : O → Matrix (Old V n) C ℝ) (J : Finset ℕ) :
    (prefixCosting C).le (twinTable time (within time J K) (within time J L) G)
      (∑ j ∈ J, density time K L G j) := by
  let M (o : O) := twinTable (fun _ : Unit => time o) (oneRow (K o)) (oneRow (L o)) (fun _ => G o)
  have h₁ (o : O) : (prefixCosting C).le (M o) (mass K L G o) := by
    refine (prefixCosting C).mono ?_ (cost_twin_free _ _ _ _ (norm_nonneg 4 (G o)) (fun _ => le_rfl))
    rw [mass,norm_oneRow,norm_oneRow]
    exact le_of_eq (by ring)
  have h₂ : twinTable time (within time J K) (within time J L) G =
      fun q i => ∑ o with time o ∈ J, M o q i := by
    funext q i
    simp only [M,twinTable,sum_filter,univ_unique,sum_singleton,oneRow,within,of_apply]
    exact sum_congr rfl fun o _ => by split_ifs <;> simp
  rw [sum_density,h₂]
  exact (prefixCosting C).sum _ fun o _ => h₁ o

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end

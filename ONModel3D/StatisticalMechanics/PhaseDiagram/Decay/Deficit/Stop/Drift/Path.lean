module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rough
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Variation

/-! Prefix bounds from a splitting on all steps before the stop. The smaller of the two
orientations may be taken separately in every term. See positive/insert.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset Schatten

variable {R C D : Type} [Fintype D]

/-- All increments up to the beginning of step `s`. -/
theorem sum_timed (t : D → ℕ) (X : Matrix D R ℝ) (Y : Matrix D C ℝ) (s : ℕ) :
    ∑ j ∈ range s, timed t X Y j = Xᵀ * early (fun i => t i + 1) s Y := by
  simp only [timed]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_range]
  ext r c
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply, early, of_apply, Nat.succ_le_iff]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp [vecMulVec_apply]

theorem timed_transpose (t : D → ℕ) (X : Matrix D R ℝ) (Y : Matrix D C ℝ) (s : ℕ) :
    (timed t X Y s)ᵀ = timed t Y X s := by
  simp only [timed, transpose_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · ext x y
    exact mul_comm _ _
  · exact transpose_zero

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {K τ : ℕ}
  {G : ℕ → Matrix R C ℝ} {P : ℕ → Prop} {a b : ℝ}

theorem Splits.mono (h : Splits K G P a) (hab : a ≤ b) : Splits K G P b := by
  obtain ⟨q,T,hT,t,U,V,h₁,h₂,h₃⟩ := h
  exact ⟨q,T,hT,t,U,V,h₁,h₂,h₃.trans hab⟩

theorem Splits.nonneg (h : Splits K G P a) : 0 ≤ a := by
  obtain ⟨q,T,hT,t,U,V,h₁,h₂,h₃⟩ := h
  exact (sum_nonneg fun i _ => le_min (mul_nonneg (top_nonneg _) (norm_nonneg _ _))
    (mul_nonneg (norm_nonneg _ _) (top_nonneg _))).trans h₃

theorem Splits.transpose (h : Splits K G P a) : Splits K (fun j => (G j)ᵀ) P a := by
  obtain ⟨q,T,hT,t,U,V,h₁,h₂,h₃⟩ := h
  refine ⟨q,T,hT,t,V,U,h₁,fun j hj => ?_,?_⟩
  · simp only [h₂ j hj, transpose_sum, timed_transpose]
  · exact le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [mul_comm (top (V i)),
      mul_comm (Schatten.norm 4 (V i)), min_comm])) h₃

/-- The row-square bound on the stopped prefix sums. -/
theorem rough_of_splits : ∃ D₀ > 0, ∀ {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] {K τ : ℕ} {G : ℕ → Matrix R C ℝ} {a : ℝ}, Splits K G (· < τ) a →
      Rough K (fun s => ∑ j ∈ range (min s τ), G j) (D₀ * a) := by
  classical
  obtain ⟨D₀,hD,h⟩ := rough_prefix
  refine ⟨D₀,hD,fun {R C} _ _ _ _ {K τ G a} ⟨q,T,hT,t,U,V,h₁,h₂,h₃⟩ => ?_⟩
  let b (i : Fin q) := min (top (U i) * Schatten.norm 4 (V i)) (Schatten.norm 4 (U i) * top (V i))
  have hb (i : Fin q) : 0 ≤ D₀ * b i := mul_nonneg hD.le
    (le_min (mul_nonneg (top_nonneg _) (norm_nonneg _ _)) (mul_nonneg (norm_nonneg _ _) (top_nonneg _)))
  have hu (i : Fin q) : Rough K (fun s => ∑ j ∈ range s, timed (t i) (U i) (V i) j) (D₀ * b i) := by
    obtain ⟨h₄,h₅⟩ := (h K (fun x => t i x + 1) (U i) (V i)).2
    simp only [sum_timed, early_eq, ← Matrix.mul_assoc, b]
    rcases le_total (top (U i) * Schatten.norm 4 (V i)) (Schatten.norm 4 (U i) * top (V i)) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have h₄ := Rough.sum univ (fun i _ => hu i) fun i _ => hb i
  have h₅ := h₄.mono (sum_nonneg fun i _ => hb i) (b := D₀ * a)
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h₃ hD.le)
  obtain ⟨E,hE,h₆,h₇⟩ := h₅
  refine ⟨E,hE,h₆,fun s hs => ?_⟩
  have h₈ : ∑ j ∈ range (min s τ), G j = ∑ i, ∑ j ∈ range (min s τ), timed (t i) (U i) (V i) j := by
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun j hj => h₂ j (lt_min_iff.mp (mem_range.mp hj)).2
  simp only [h₈]
  exact h₇ _ ((min_le_left _ _).trans hs)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end

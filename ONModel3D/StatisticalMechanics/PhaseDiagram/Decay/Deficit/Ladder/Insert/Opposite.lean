module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Price
import Mathlib.Algebra.Order.Star.Real

/-! The costs of the insertions of low tables on the side opposite to the observation.
See positive/insert.md, the first case of the noise, and positive/creation.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O : Type} [Fintype V] [DecidableEq V] {b : ℕ} (Λ : Scale V) [Fintype O] [DecidableEq O]

/-- The fourth powers over the windows of the new slots have a small sum. -/
def SumGain (r₀ m : ℕ) (K : Matrix O (Fin b → V) ℝ) (α e : ℝ) : Prop :=
  norm 4 K ≤ α ∧ ∀ i < m, ∀ a δ,
    ∑ t, norm 4 (columnPart (newLabel Λ (width Λ (r₀*2^i)) a δ) t K) ^ 4 ≤ (α * decay r₀ i e) ^ 4

variable {Λ}

theorem four_bound {c e : ℝ} {r₀ i : ℕ} {α cX cY : ℝ} (hX : 0 ≤ cX) (hY : 0 ≤ cY)
    (h : c^4 ≤ (α * decay r₀ i e)^4 * (cX*cY)^2) (hα : 0 ≤ α) :
    c ≤ α * √(cX*cY) * decay r₀ i e := by
  have hd := decay_nonneg r₀ i e
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h.trans_eq ?_)
  have h1 : √(cX*cY)^4 = (cX*cY)^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg hX hY)]
  calc _ = α^4 * decay r₀ i e^4 * (cX*cY)^2 := by ring
    _ = α^4 * decay r₀ i e^4 * √(cX*cY)^4 := by rw [h1]
    _ = _ := by ring

/-- New slots opposite to the observation. The gain is on the low table, or on the current
tables. -/
theorem other_price {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] {K : Matrix O (Fin b → V) ℝ}
        {F : O → Matrix (Old V n ⊕ C) (Old V n ⊕ C) ℝ} {CX : Matrix C C ℝ}
        {CY : Matrix (Old V n) (Old V n) ℝ} {α cX cY : ℝ}, Corner F CX CY → norm 4 K ≤ α →
          norm 4 CX ≤ cX → norm 4 CY ≤ cY → Level (fun o y c => (F o).toBlocks₂₁ c y) →
          (SumGain Λ r₀ m K α (((b:ℝ)+3)/2) ∨ OldGain Λ r₀ m CY cY (2*((b:ℝ)+3))) →
          norm 4 (observed (insertion Λ P (otherTable K fun o => (F o).toBlocks₂₁))) ≤
            D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * √(cX*cY))) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ {K F CX CY α cX cY} hF hK hX hY hs hg => ?_⟩
  have hX0 := (norm_nonneg 4 CX).trans hX
  have hY0 := (norm_nonneg 4 CY).trans hY
  have hα := (norm_nonneg 4 K).trans hK
  refine h Λ (schattenCosting Unit (O × C) (p := 4) (by norm_num)) hΛ hr.height_pos hr.first
    hr.double hr.last P (M := otherTable K fun o => (F o).toBlocks₂₁) (fun k x y c i => ?_)
    (by positivity) ?_ fun i hi a s δ => ?_
  · simp only [otherTable]
    exact congrArg (_ * ·) (hs i.2.1 k y c i.2.2)
  · refine (norm_other_free K _ (Real.sqrt_nonneg (cX*cY)) fun o => (hF.norm_le o).trans
      (Real.sqrt_le_sqrt (mul_le_mul hX hY (norm_nonneg 4 CY) hX0))).trans ?_
    exact mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)
  · change norm 4 _ ≤ _
    rw [norm_other Λ _ a s δ K _ (by norm_num)]
    refine four_bound hX0 hY0 ?_ hα
    have h3 := norm_nonneg 4 CX
    have h4 := norm_nonneg 4 CY
    have h5 := norm_nonneg 4 K
    rcases hg with hg | hg
    · refine (hF.other_sum K _ _).trans ?_
      have h1 := hg.2 i hi a δ
      gcongr
    · have hd := decay_nonneg r₀ i (2*((b:ℝ)+3))
      refine (hF.other_max K _ _ (hg.2 i hi s) (mul_nonneg hY0 hd)).trans ?_
      calc _ ≤ α^4 * (cX^2 * cY * (cY * decay r₀ i (2*((b:ℝ)+3)))) := by gcongr
        _ = _ := by
            have h6 : decay r₀ i (((b:ℝ)+3)/2) ^ 4 = decay r₀ i (2*((b:ℝ)+3)) := by
              rw [show 4 = 2*2 from rfl, pow_mul, decay_sq, decay_sq]
              congr 1; ring
            rw [mul_pow, h6]
            ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end

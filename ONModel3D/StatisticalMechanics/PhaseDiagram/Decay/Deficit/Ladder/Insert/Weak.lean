module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Gain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Segment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Quad
import Mathlib.Algebra.Order.Star.Real

/-! Comparing the window estimates used by the different kinds of insertions.
A Hilbert–Schmidt estimate on each window supplies both fourth-norm estimates. See
positive/insert.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O : Type} [Fintype V] [DecidableEq V] [Fintype O] {Λ : Scale V}
  {r₀ m b : ℕ} {X Y : Matrix O (Fin b → V) ℝ} {α β p e e' : ℝ}


theorem NewGain.mono (h : NewGain Λ r₀ m p X α e) (hr : 0 < r₀) (hα : α ≤ β) (he : e' ≤ e) :
    NewGain Λ r₀ m p X β e' :=
  ⟨h.1.trans hα,fun i hi a δ t => (h.2 i hi a δ t).trans
    (mul_le_mul hα (decay_anti hr i he) (decay_nonneg _ _ _) ((norm_nonneg _ _).trans (h.1.trans hα)))⟩

theorem NewGain.four (h : NewGain Λ r₀ m 2 X α e) : NewGain Λ r₀ m 4 X α e :=
  ⟨(norm_four_le_two _).trans h.1,fun i hi a δ t => (norm_four_le_two _).trans (h.2 i hi a δ t)⟩

theorem NewGain.sum (h : NewGain Λ r₀ m 2 X α (2*e)) : SumGain Λ r₀ m X α e := by
  have hα := (norm_nonneg _ _).trans h.1
  refine ⟨h.four.1,fun i hi a δ => ?_⟩
  let l := newLabel Λ (width Λ (r₀*2^i)) a δ
  have hd := decay_nonneg r₀ i e
  have h₁ : ∑ t, norm 2 (columnPart l t X) ^ 2 ≤ α^2 := by
    rw [sum_columnPart_two]
    exact pow_le_pow_left₀ (norm_nonneg _ _) h.1 2
  have h₂ (t) : norm 4 (columnPart l t X) ^ 4 ≤
      (α * decay r₀ i (2*e))^2 * norm 2 (columnPart l t X)^2 := by
    change norm 4 (columnPart l t X) ^ (2+2 : ℕ) ≤ _
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _ _) (h.four.2 i hi a δ t) 2)
      (pow_le_pow_left₀ (norm_nonneg _ _) (norm_four_le_two _) 2) (sq_nonneg _) (sq_nonneg _)
  refine (sum_le_sum fun t _ => h₂ t).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq (by rw [← decay_sq]; ring)

theorem SumGain.mono (h : SumGain Λ r₀ m X α e) (hr : 0 < r₀) (hα : α ≤ β) (he : e' ≤ e) :
    SumGain Λ r₀ m X β e' := by
  have h₀ := (norm_nonneg _ _).trans h.1
  exact ⟨h.1.trans hα,fun i hi a δ => (h.2 i hi a δ).trans
    (pow_le_pow_left₀ (mul_nonneg h₀ (decay_nonneg _ _ _))
      (mul_le_mul hα (decay_anti hr i he) (decay_nonneg _ _ _) (h₀.trans hα)) 4)⟩

theorem SumGain.add (h : SumGain Λ r₀ m X α e) (h' : SumGain Λ r₀ m Y β e) :
    SumGain Λ r₀ m (X+Y) (α+β) e := by
  refine ⟨(norm_add_le (by norm_num) _ _).trans (add_le_add h.1 h'.1),fun i hi a δ => ?_⟩
  have h₁ := Low.quad_le (mul_nonneg ((norm_nonneg _ _).trans h.1) (decay_nonneg _ _ _)) (h.2 i hi a δ)
  have h₂ := Low.quad_le (mul_nonneg ((norm_nonneg _ _).trans h'.1) (decay_nonneg _ _ _)) (h'.2 i hi a δ)
  let l := newLabel Λ (width Λ (r₀*2^i)) a δ
  have h₃ (t) : columnPart l t (X+Y) = columnPart l t X + columnPart l t Y := by
    ext o z; simp only [Matrix.add_apply,columnPart_apply]; split_ifs <;> simp
  have h₄ := Low.quad_mono (fun t => norm_nonneg 4 (columnPart l t (X+Y))) fun t =>
    (congrArg (norm 4) (h₃ t)).trans_le (norm_add_le (by norm_num) _ _)
  rw [add_mul,← Low.quad_pow]
  exact pow_le_pow_left₀ (Low.quad_nonneg _) (h₄.trans ((Low.quad_add_le _ _).trans
    (add_le_add h₁ h₂))) 4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end

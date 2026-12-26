module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Indicator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Translate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Order

/-! Monotonicity and restriction of a weighted initial Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

open Finset MeasureTheory Matrix Schatten Ladder.Walk

variable {Ω Y Z I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [DecidableEq I]
    {v w : Ω → ℝ} {F : Y → Ω → ℝ} {G : Z → Ω → ℝ}

omit [DecidableEq Y] in
/-- Shrinking the event decreases the second-moment matrix in positive
semidefinite order. -/
theorem below (hv : Event v) (hw : Event w) (h : ∀ σ, v σ ≤ w σ)
    (hF : ∀ y, Tame μ (F y)) :
    Below (Cap.moment μ v F) (Cap.moment μ w F) := by
  refine (below_iff (Cap.moment_pos hv.int hv.nonneg hF).isHermitian
    (Cap.moment_pos hw.int hw.nonneg hF).isHermitian).mpr fun x => ?_
  rw [Cap.moment_dot hv.int hF, Cap.moment_dot hw.int hF]
  have hi := tame_sum (μ := μ) univ fun y _ => (Tame.const (x y)).mul (hF y)
  simp only [sq]
  exact integral_mono ((hi.mul hi).integrable hv.int) ((hi.mul hi).integrable hw.int)
    fun σ => mul_le_mul_of_nonneg_right (h σ) (mul_self_nonneg _)

omit [Fintype Y] [DecidableEq Y] in
theorem block (l : Y → I) (i : I) (μ : Measure Ω) (v : Ω → ℝ) (F : Y → Ω → ℝ) :
    rowPart l i (columnPart l i (Cap.moment μ v F)) =
      Cap.moment μ v (fun y => if l y = i then F y else 0) := by
  ext x y
  by_cases hx : l x = i <;> by_cases hy : l y = i <;>
    simp [rowPart_apply, columnPart_apply, hx, hy, Cap.moment]

/-- On one part of the partition of the positions, first contract the
diagonal coefficients and then remove the restriction. -/
theorem block_le (hv : Event v) (hw : Event w) (h : ∀ σ, v σ ≤ w σ)
    (hF : ∀ y, Tame μ (F y)) (l : Y → I) (i : I) {e : Y → Z} (he : Function.Injective e)
    {u : Y → ℝ} (hu : ∀ y, |u y| ≤ 1)
    (hf : ∀ y σ, (if l y = i then F y else 0) σ = u y * G (e y) σ) :
    Schatten.norm 4 (rowPart l i (columnPart l i (Cap.moment μ v F))) ≤
      Schatten.norm 4 (Cap.moment μ w G) := by
  let H (y) := if l y = i then F y else 0
  have ht (y) : Tame μ (H y) := by
    unfold H
    split
    · exact hF y
    · exact Tame.const 0
  rw [block]
  refine (norm_mono (by norm_num) (Cap.moment_pos hv.int hv.nonneg ht)
    (below hv hw h ht)).trans ?_
  rw [show H = fun y σ => u y * G (e y) σ from funext fun y => funext (hf y),
    Cap.moment_pull]
  exact (norm_sandwich_le (by norm_num) (Cap.diagonal_le hu) _).trans
    (norm_part_le (by norm_num) _ he he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
end

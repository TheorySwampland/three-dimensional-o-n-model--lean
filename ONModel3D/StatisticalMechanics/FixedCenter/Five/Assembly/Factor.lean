module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly.Trial

/-! One multiple of the averaged expense covers both the price baseline and all observation levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly

open MeasureTheory Filter
open Outer (Table)
open Schedule (size level width cutoff factor copies)
open Exchange (Cost)
open Closure (p slack power)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Table N V E} {D F C CL t : ℝ} {d : V → ℝ}


def multiple (D CL C : ℝ) := 3 * Passage.costFactor D CL C

theorem multiple_one (hD : 0 ≤ D) (hl : 1 ≤ CL) (hc : 0 < C) : 1 ≤ multiple D CL C := by
  unfold multiple
  linarith only [Passage.factor_one hD hl hc.le]

theorem dominates (hD : 0 ≤ D) (hl : 1 ≤ CL) (hc : 0 < C) (ht : 0 < t) :
    1 ≤ multiple D CL C * copies t * size t ^ 4 :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (multiple_one hD hl hc) (Schedule.copies_one ht))
    (one_le_pow₀ (Schedule.size_one t))

theorem beats (hD : 0 ≤ D) (hl : 1 ≤ CL) (hc : 0 < C) (t : ℝ) :
    Passage.costFactor D CL C * copies t * (1+(level t:ℝ))^2 *
      ((↑(2 * level t : ℕ) : ℝ)+3) ≤ multiple D CL C * copies t * size t ^ 4 := by
  have h₀ := Schedule.size_one t
  have h₁ := zero_le_one.trans (Passage.factor_one hD hl hc.le)
  have h₂ : (↑(2 * level t : ℕ) : ℝ)+3 ≤ 3*size t^2 := by
    push_cast
    have hx := le_self_pow₀ h₀ (by decide : 2 ≠ (0:ℕ))
    unfold size at *
    linarith only [hx,h₀]
  refine (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ Passage.costFactor D CL C * copies t * (1+(level t:ℝ))^2 by positivity)).trans_eq ?_
  unfold multiple size
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Assembly
end

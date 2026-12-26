module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Split

/-! Interpolate the two low norms at seven halves for the reported test or take
the fourth norm directly for the initial one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition

/-- The Schatten exponent and the width exponent before taking a square root. -/
inductive Mode : ℝ → ℝ → Prop
  | start : Mode 4 (1/8)
  | cap : Mode (7/2) (1/25)

variable {q γ u M : ℝ} {r : ℕ} {α β : Type} [Fintype α] [Fintype β]
    {T : α → β → ℝ}

theorem Mode.two (h : Mode q γ) : 2 ≤ q := by cases h <;> norm_num
theorem Mode.width (h : Mode q γ) : γ ≤ 1/8 := by cases h <;> norm_num

theorem Mode.pure (h : Mode q γ) (hr : 1 ≤ r)
    (h₁ : Cross (13/4) T ((r:ℝ)^2)) (h₂ : Cross 4 T ((r:ℝ)^(-200:ℝ))) :
    Cross q T ((r:ℝ)^(-70:ℝ)) := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  intro _
  cases h with
  | start =>
    exact h₂.trans (Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num))
  | cap =>
    refine (Cross.seventh h₁ h₂).trans ?_
    rw [← Real.rpow_two (r:ℝ),← Real.rpow_mul hr₀.le,← Real.rpow_mul hr₀.le,
      ← Real.rpow_add hr₀]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)

theorem Mode.band (h : Mode q γ) (hr : 1 ≤ r) (hu : 0 < u) (hu' : u ≤ 1)
    (h₁ : Cross (13/4) T ((r:ℝ)^(M+1))) (h₂ : Cross 4 T ((r:ℝ)^(M+1)*u^(1/8:ℝ))) :
    Cross q T ((r:ℝ)^(M+1)*u^γ) := by
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  intro _
  cases h with
  | start => exact h₂
  | cap =>
    refine (Cross.seventh h₁ h₂).trans ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ (r:ℝ)^(M+1)) (by positivity),
      ← mul_assoc,← Real.rpow_add (by positivity : 0 < (r:ℝ)^(M+1)),
      show (13:ℝ)/21+8/21 = 1 by norm_num,Real.rpow_one,← Real.rpow_mul hu.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num))
      (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end

module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Definition
import Mathlib.Tactic

/-! Positivity, normalization and linearity before conditioning on the
exterior portion of the marked bond configuration. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score

open MeasureTheory ExternalField
open ShortArm.Flag (Bond bonds)
open LeeYang (prior)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {Λ : Finset Site} {w : Profile N}
  {ψ : Pattern N Λ → ℝ} {F G : Finset Bond → ℝ}

theorem integrable (β : ℝ) (a : Fin N) (w : Profile N)
    (hψ : Continuous ψ) (F : Finset Bond → ℝ) :
    Integrable (fun σ => ψ σ * Flag.test β a Λ F σ * Real.exp (action β Λ w 0 σ))
      (prior ↥Λ N) :=
  ((hψ.mul (Flag.continuous_test β a Λ F)).mul
    (Mixed.continuous_action β Λ w 0).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mono (hβ : 0 ≤ β) (hψ : Continuous ψ) (hp : ∀ σ, 0 ≤ ψ σ)
    (hle : ∀ A ⊆ bonds Λ, F A ≤ G A) :
    score β a Λ w ψ F ≤ score β a Λ w ψ G :=
  integral_mono (integrable β a w hψ F) (integrable β a w hψ G)
    fun σ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Flag.draw_mono hβ hle) (hp σ)) (Real.exp_pos _).le

theorem total (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N) :
    score β a Λ w (fun _ => 1) (fun _ => 1) = LeeYang.partition (action β Λ w 0) := by
  simp only [score,Flag.test,Flag.draw_one,one_mul,LeeYang.partition]

theorem normalize (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (F : Finset Bond → ℝ) :
    score β a Λ w (fun _ => 1) F =
      LeeYang.mean (action β Λ w 0) (Flag.test β a Λ F) * LeeYang.partition (action β Λ w 0) := by
  have hp := LeeYang.partition_pos (Mixed.continuous_action β Λ w 0)
  simp only [LeeYang.mean,div_mul_cancel₀ _ hp.ne',score,one_mul]

theorem smul (c : ℝ) (F : Finset Bond → ℝ) :
    score β a Λ w ψ (fun A => c * F A) = c * score β a Λ w ψ F := by
  simp only [score,Flag.test,Flag.draw_mul,mul_left_comm (ψ _) c,
    mul_assoc,integral_const_mul]

theorem sum {ι : Type*} (hψ : Continuous ψ) (S : Finset ι) (f : ι → Finset Bond → ℝ) :
    score β a Λ w ψ (fun A => ∑ x ∈ S, f x A) = ∑ x ∈ S, score β a Λ w ψ (f x) := by
  simp only [score,Flag.test,Flag.draw_sum,Finset.mul_sum,Finset.sum_mul]
  exact integral_finsetSum _ fun x _ => integrable β a w hψ (f x)

theorem sub (hψ : Continuous ψ) (F G : Finset Bond → ℝ) :
    score β a Λ w ψ (fun A => F A - G A) = score β a Λ w ψ F - score β a Λ w ψ G := by
  simp only [score,Flag.test,Flag.draw_sub,mul_sub,sub_mul]
  exact integral_sub (integrable β a w hψ F) (integrable β a w hψ G)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score

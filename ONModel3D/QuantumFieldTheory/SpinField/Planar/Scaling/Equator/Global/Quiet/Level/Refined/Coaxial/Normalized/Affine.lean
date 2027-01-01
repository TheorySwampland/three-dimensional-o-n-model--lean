module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Affine coordinates of an allowed displacement relative
to two distinct members of the three-point scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
namespace Normalized

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

structure Blend (b₁ b₂ c α β : ℝ) : Prop where
  add : α+β = 1
  point : α*b₁ + β*b₂ = c
  left : |α| ≤ 2
  right : |β| ≤ 2

theorem allowed_bound (hp : 0 < b) (hc : Allowed b c) : |c| ≤ b := by
  rcases hc with h|h|h <;> rw [h] <;> simp [abs_of_pos hp,hp.le]

theorem separated (hp : 0 < b) (h₁ : Allowed b b₁) (h₂ : Allowed b b₂)
    (hn : b₁ ≠ b₂) : b ≤ |b₁-b₂| := by
  rcases le_total b₁ b₂ with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have ht := lt_of_le_of_ne h hn
    rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;>
      linarith only [h₁,h₂,hp,ht]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have ht := lt_of_le_of_ne h (Ne.symm hn)
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;>
    linarith only [h₁,h₂,hp,ht]

theorem blend (hp : 0 < b) (h₁ : Allowed b b₁) (h₂ : Allowed b b₂)
    (hn : b₁ ≠ b₂) (hc : Allowed b c) : ∃ α β, Blend b₁ b₂ c α β := by
  have hd := separated hp h₁ h₂ hn
  have hz := sub_ne_zero.mpr hn
  have he := hp.trans_le hd
  refine ⟨(c-b₂)/(b₁-b₂),(b₁-c)/(b₁-b₂),?_,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [abs_div,div_le_iff₀ he]
    exact (abs_sub _ _).trans (by linarith only [allowed_bound hp hc,allowed_bound hp h₂,hd])
  rw [abs_div,div_le_iff₀ he]
  exact (abs_sub _ _).trans (by linarith only [allowed_bound hp h₁,allowed_bound hp hc,hd])

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end

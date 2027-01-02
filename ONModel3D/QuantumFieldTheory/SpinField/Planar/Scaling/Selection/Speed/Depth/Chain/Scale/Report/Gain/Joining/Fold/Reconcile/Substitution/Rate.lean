module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chart substitution is paid once. Its two moved errors and the original terminal error still fit the allowance of the finite program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution

open Filter Real

variable {σ η c δ : ℝ}

theorem small (hc : 0 < c) (hδ : 0 < δ) :
    ∃ σ > (0:ℝ), 4*σ ≤ c ∧ 8*σ ≤ 1 ∧ 8*σ ≤ δ := by
  refine ⟨min (min c 1) δ / 8,div_pos (lt_min (lt_min hc one_pos) hδ) (by norm_num),?_,?_,?_⟩
  · linarith only [hc,(min_le_left (min c 1) δ).trans (min_le_left ..)]
  · linarith only [(min_le_left (min c 1) δ).trans (min_le_right ..)]
  linarith only [min_le_right (min c 1) δ]

theorem rate (hσ : 0 < σ) (h₁ : 8*σ ≤ 1) (hδ : 8*σ ≤ δ) :
    ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, l ≤ j → ∀ a : ℝ, a ≤ exp (σ*l) →
      a*(exp (-1*l) + exp (-δ*l)) + exp (-1*j) ≤ exp (-(4*σ)*l) := by
  have h : Tendsto (fun l : ℕ => exp (3*σ*l)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [h.eventually_ge_atTop 3] with l hl j hj a ha
  have h₂ : -1*(l:ℝ) ≤ -(8*σ)*l :=
    mul_le_mul_of_nonneg_right (neg_le_neg h₁) (Nat.cast_nonneg _)
  have h₃ : -δ*(l:ℝ) ≤ -(8*σ)*l :=
    mul_le_mul_of_nonneg_right (neg_le_neg hδ) (Nat.cast_nonneg _)
  have h₄ : -1*(j:ℝ) ≤ -(7*σ)*l := by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hj,h₂,mul_nonneg hσ.le (Nat.cast_nonneg (α:=ℝ) l)]
  refine (add_le_add (mul_le_mul ha (add_le_add (exp_le_exp.mpr h₂)
    (exp_le_exp.mpr h₃)) (by positivity) (exp_pos _).le) (exp_le_exp.mpr h₄)).trans ?_
  rw [mul_add,← exp_add,show σ*(l:ℝ) + -(8*σ)*l = -(7*σ)*l by ring]
  have h₅ := mul_le_mul_of_nonneg_right hl (exp_pos (-(7*σ)*l)).le
  rw [← exp_add,show 3*σ*l + -(7*σ)*l = -(4*σ)*l by ring] at h₅
  linarith only [h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution
end

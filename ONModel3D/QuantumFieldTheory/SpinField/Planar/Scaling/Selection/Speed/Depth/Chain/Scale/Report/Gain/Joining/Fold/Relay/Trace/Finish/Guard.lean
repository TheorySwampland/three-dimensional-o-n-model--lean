module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The strong norm rate is independent of the requested precision. One spare exponential absorbs both the last prediction and the residual at full volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Filter Real
open scoped Topology

variable {σ α H M η S L W : ℝ} {j k m N : ℕ}

structure Guard (j k : ℕ) (σ α H M η S L W : ℝ) : Prop where
  short : 6*exp (σ*j) ≤ exp (H*j)
  cap : exp (σ*j)*(3*exp (H*j)) ≤ exp ((H+2)*j)
  error : exp (σ*j)*(exp (-(M+3)*j)+η*exp (H*j)) ≤ exp (-M*j)
  small : ∀ d : ℕ, (d:ℝ) ≤ L*(j:ℝ)^k →
    exp (σ*j)*((d:ℝ)^3*(3*(6*exp (σ*j)))) ≤ exp (6*α*j)
  large : ∀ d : ℕ, (d:ℝ)^3*(η*exp (H*j)) ≤ 1 →
    exp (σ*j)*(3*(S*(W*exp (4*α*j))+(d:ℝ)^3*(η*exp (H*j)))) ≤ exp (6*α*j)

theorem supply (hσ : 0 < σ) (hα : σ ≤ α) (hα' : α ≤ 1)
    (hH : 2 ≤ H) (M S L W : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ η : ℝ, η*exp (H*j) ≤ exp (-(M+3)*j) → Guard j k σ α H M η S L W := by
  have ha := hσ.trans_le hα
  filter_upwards [Clock.beginning (show σ < H by linarith),Clock.large one_pos 3,
    Clock.large ha (3*(S*W+1)),Clock.polynomial ha (18*L^3) (k*3)]
    with j h₁ h₂ h₃ hv η he
  have hstep := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) j)
  have hunit := mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg (α := ℝ) j)
  have hpos := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) j)
  refine ⟨h₁,?_,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
      (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hstep,hunit]
  · refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (exp_pos _).le).trans ?_
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((show (2:ℝ) ≤ 3 by norm_num).trans h₂) (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hstep,hunit,Nat.cast_nonneg (α := ℝ) j]
  · intro d hd
    rw [pow_mul,mul_assoc,← mul_pow] at hv
    have he' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 3)
      (by norm_num : (0:ℝ) ≤ 18)).trans hv
    rw [show (d:ℝ)^3*(3*(6*exp (σ*j))) = (18*d^3)*exp (σ*j) by ring]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (exp_pos _).le)
      (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hstep,hpos]
  intro d hd
  have h₄ : 1 ≤ exp (4*α*j) := one_le_exp_iff.mpr (by positivity)
  have h₅ : 3*(S*(W*exp (4*α*j))+(d:ℝ)^3*(η*exp (H*j))) ≤ exp (α*j)*exp (4*α*j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
    linarith only [hd,h₄]
  refine (mul_le_mul_of_nonneg_left h₅ (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hstep]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end

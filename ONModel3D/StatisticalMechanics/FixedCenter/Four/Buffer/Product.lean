module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! To bound the product over the four arms it suffices to keep
one largest exponent. This avoids any independence assumption on
the central coordinate shared by two arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window Finset

variable {m : ℕ} {β Δ : ℝ}

private theorem product_le (hβ : 0 < β) (u v : ℝ) :
    Real.exp (16 * (Real.exp 2 * u * v)) ≤
      Real.exp (centerRate β * u^2) + Real.exp (leafRate β * v^2) := by
  have hc := centerRate_pos hβ
  have he : centerRate β * leafRate β = (16*Real.exp 2)^2 := by
    rw [leafRate, mul_div_cancel₀ _ hc.ne']
  have h : 2 * (16 * (Real.exp 2 * u * v)) ≤ centerRate β * u^2 + leafRate β * v^2 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [sq_nonneg (centerRate β * u - 16 * Real.exp 2 * v),
      congrArg (fun t => t * v^2) he]
  rcases le_total (centerRate β * u^2) (leafRate β * v^2) with hd | hd
  · exact (Real.exp_le_exp.mpr (by linarith only [h,hd])).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  exact (Real.exp_le_exp.mpr (by linarith only [h,hd])).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)

def majorant (β : ℝ) (i : Arm) (x : Sample m) :=
  Real.exp (centerRate β * ‖x.1 i.2‖^2) +
  Real.exp (leafRate β * ‖Polar.last (x.2 i)‖^2)

theorem arm_card : Fintype.card Arm = 4 := by simp [Arm]

theorem fourth_le (hβ : 0 < β) (x : Sample m) :
    bound β x ^ 4 ≤ Real.exp (8*β*Real.cosh 1) * ∑ i, majorant β i x := by
  let f (i : Arm) := Real.exp 2 * ‖x.1 i.2‖ * ‖Polar.last (x.2 i)‖
  obtain ⟨i,hi,hf⟩ := exists_max_image univ f univ_nonempty
  have hs := sum_le_card_nsmul univ f (f i) hf
  rw [nsmul_eq_mul, card_univ, arm_card] at hs
  norm_num at hs
  calc
    bound β x ^ 4 = Real.exp ((2 * β * Real.cosh 1 + ∑ k, f k) * (↑(4:ℕ):ℝ)) := by
      rw [Real.exp_mul_natCast]; rfl
    _ ≤ Real.exp (8*β*Real.cosh 1) * Real.exp (16 * f i) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hs]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine le_trans (product_le hβ ‖x.1 i.2‖ ‖Polar.last (x.2 i)‖) ?_
      exact single_le_sum (f := fun j => majorant β j x)
        (fun j _ => by unfold majorant; positivity) hi

theorem majorant_bound (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β) (i : Arm) :
    Integrable (majorant β i) (law β m Δ) ∧
    (∫ x, majorant β i x ∂law β m Δ) ≤ ceiling (centerRate β) + ceiling (leafRate β) := by
  obtain ⟨hc,he⟩ := center_square m Δ hβ i.2
  obtain ⟨hl,hf⟩ := last_square hβ hΔ hm i
  refine ⟨hc.fun_add hl,?_⟩
  rw [show majorant (m := m) β i = fun x =>
    Real.exp (centerRate β * ‖x.1 i.2‖^2) + Real.exp (leafRate β * ‖Polar.last (x.2 i)‖^2)
    from rfl, integral_add hc hl]
  exact add_le_add he hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end

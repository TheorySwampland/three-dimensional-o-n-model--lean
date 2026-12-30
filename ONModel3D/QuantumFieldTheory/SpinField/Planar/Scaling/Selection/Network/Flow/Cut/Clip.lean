module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Estimate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary fourth moments bound the cost of clipping a real window uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L K ε : ℝ}

def clip (L x : ℝ) : ℝ := max (-L) (min L x)

theorem abs_clip (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hL) (min_le_left _ _)⟩

theorem measurable_clip (L : ℝ) : Measurable (clip L) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem clip_loss (hL : 0 < L) (x : ℝ) : (x-clip L x)^2 ≤ x^4/L^2 := by
  have h : |x-clip L x| * L ≤ x^2 := by
    rcases le_total x (-L) with h|h
    · rw [clip,min_eq_right (h.trans (neg_le_self hL.le)),max_eq_left h,
        abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [sq_nonneg x,sq_nonneg L,sq_nonneg (x+L)]
    rcases le_total x L with h'|h'
    · rw [clip,min_eq_right h',max_eq_right h,sub_self,abs_zero,zero_mul]
      exact sq_nonneg _
    rw [clip,min_eq_left h',max_eq_right (neg_le_self hL.le),abs_of_nonneg (sub_nonneg.mpr h')]
    nlinarith only [sq_nonneg x,sq_nonneg L,sq_nonneg (x-L)]
  rw [le_div_iff₀ (by positivity : 0 < L^2),← mul_pow]
  have ht := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hL.le) h 2
  rwa [mul_pow,sq_abs,← mul_pow,← pow_mul] at ht

theorem clip_integral {X : Ω → ℝ}
    (hi : Integrable (fun ω => X ω ^ 4) μ) (hk : (∫ ω, X ω ^ 4 ∂μ) ≤ K)
    (hL : 0 < L) (h : Real.sqrt K ≤ ε * L) :
    (∫ ω, (X ω - clip L (X ω)) ^ 2 ∂μ) ≤ ε^2 := by
  have he : 0 ≤ K := (integral_nonneg (f := fun ω => X ω^4) (fun _ => by positivity)).trans hk
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.div_const (L^2)) (.of_forall fun ω => clip_loss hL (X ω))).trans ?_
  rw [integral_div,div_le_iff₀ (by positivity : 0 < L^2),← mul_pow]
  exact hk.trans ((Real.sq_sqrt he).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end

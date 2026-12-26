module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Scaled
import Mathlib.Tactic

/-! The singular zero mode gives the entire leading drop in magnetization between the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}

theorem corrected_deriv (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => velocity N L β ρ m r u + d N / u)
      (d N * regularPart r t + residual N L β ρ m r t) t := by
  have h := (velocity_deriv N L β ρ m r t).fun_add
    ((hasDerivAt_const t (d N)).div (hasDerivAt_id' t) ht.ne')
  exact h.congr_deriv (by rw [residual, curvature_eq (NeZero.pos r) ht]; ring)

theorem Estimate.drop (he : Estimate N β ρ m r a b) (hs : Span a b) :
    Tendsto (fun L => a L * (velocity N L β ρ m r (a L) - velocity N L β ρ m r (b L)))
      widths (𝓝 (-d N)) := by
  obtain ⟨K,_,hK⟩ := regularPart_le (NeZero.pos r)
  have hd := (regularPart_limit (NeZero.pos r)).const_mul (d N)
  rw [mul_zero] at hd
  have h₁ : ∀ t, 0 < t → |d N * regularPart r t| ≤ d N * K := by
    intro t ht
    rw [abs_of_nonneg (mul_nonneg (d_nonneg _) (regularPart_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (hK t ht) (d_nonneg _)
  have h₂ := hs.scaled (fun L _ ht => corrected_deriv N L β ρ m r ht) h₁ hd (fun _ => he.uniform hs)
  have h₃ := (h₂.sub_const (d N)).add (hs.ratio.const_mul (d N))
  rw [zero_sub, mul_zero, add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [hs.positive] with L hL
  have := hL.1
  have := zero_lt_one.trans hL.2.2
  field_simp
  ring

theorem Estimate.low_bounded (he : Estimate N β ρ m r a b) (hs : Span a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L in widths, a L ^ 2 * longitudinal N L β ρ m r (a L) ≤ K := by
  obtain ⟨C,hC,hc⟩ := regularPart_le (NeZero.pos r)
  have hd := d_nonneg N
  refine ⟨1 + d N * (1 + C), by positivity, ?_⟩
  filter_upwards [hs.positive, he.uniform hs zero_lt_one] with L hL h
  have ha := hL.1
  have hu := le_of_abs_le (h _ ⟨le_rfl, (hL.2.1.trans hL.2.2).le⟩)
  rw [residual, curvature_eq (NeZero.pos r) ha] at hu
  have ha' : a L ^ 2 ≤ 1 := (pow_le_pow_left₀ ha.le hL.2.1.le 2).trans_eq (one_pow _)
  have hi := mul_le_mul_of_nonneg_left (hc _ ha) (sq_nonneg (a L))
  have hv := mul_le_mul_of_nonneg_right ha' hC.le
  have hw := mul_le_mul_of_nonneg_left hu (sq_nonneg (a L))
  rw [mul_sub, mul_left_comm (a L ^ 2), mul_add, mul_div_cancel₀ _ (pow_pos ha 2).ne'] at hw
  linarith only [hw,ha',mul_le_mul_of_nonneg_left (hi.trans hv) hd]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

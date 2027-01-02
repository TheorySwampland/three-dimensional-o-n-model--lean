module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A quadratic moment controls the error of replacing an unbounded observation by an honest bounded test, both on the lattice and in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open MeasureTheory Filter
open Stress.Fixed.Construction.Trim (clip clip_bound clip_error excess)
open scoped Topology Classical

theorem clip_loss {a : ℝ} (ha : 0 < a) (x : ℝ) : a * |x - clip a x| ≤ x ^ 2 := by
  rw [clip_error ha.le,Stress.Fixed.Construction.Trim.excess]
  split
  · rename_i h
    rw [mul_one,mul_one,← sq_abs x,pow_two]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) ha.le).trans
      (mul_le_mul_of_nonneg_right h.le (abs_nonneg _))
  simp only [mul_zero,sub_zero]
  exact sq_nonneg _

theorem clip_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hb : ∀ ω, |X ω| ≤ M)
    (h₀ : Integrable (fun ω => X ω * Y ω) μ)
    (h₁ : Integrable (fun ω => X ω * clip a (Y ω)) μ)
    (h₂ : Integrable (fun ω => Y ω ^ 2) μ) :
    a * |(∫ ω, X ω * Y ω ∂μ) - ∫ ω, X ω * clip a (Y ω) ∂μ| ≤
      M * ∫ ω, Y ω ^ 2 ∂μ := by
  rw [← integral_sub h₀ h₁]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ha.le).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono ((h₀.sub h₁).abs.const_mul _) (h₂.const_mul M) fun ω => ?_
  change a * |X ω * Y ω - X ω * clip a (Y ω)| ≤ _
  rw [← mul_sub,abs_mul,mul_left_comm]
  exact mul_le_mul (hb _) (clip_loss ha _) (mul_nonneg ha.le (abs_nonneg _)) hM

theorem clip_identify {x y A : ℝ} (h : ∀ a > (0:ℝ), ∃ z,
    a * |x-z| ≤ A ∧ a * |y-z| ≤ A) : x = y := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨a,ha⟩ := exists_gt (max 0 ((A+A) / |x-y|))
  have h₀ := (le_max_left _ _).trans_lt ha
  have h₁ := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ha)
  obtain ⟨z,hx,hy⟩ := h a h₀
  have he := mul_le_mul_of_nonneg_left (abs_sub_le x z y) h₀.le
  rw [abs_sub_comm z y,mul_add] at he
  exact h₁.not_ge (he.trans (add_le_add hx hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end

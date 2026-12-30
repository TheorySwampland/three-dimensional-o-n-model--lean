module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Select a physical radius giving exactly the same integer wall
as the terminal convention. Along a moving rate the two powers in
the allowance both tend to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Real Set Peak Peak.Curvature Peak.Wall
open scoped Topology

variable {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {b : ℝ → ℝ} {t₀ c B r : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}

def wallRatio (r t : ℝ) := r * ((terminal t : ℝ) / exp t)

theorem wallRatio_scale (r t : ℝ) :
    wallRatio r t * exp t = r * terminal t := by
  rw [wallRatio, mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne']

theorem wallRatio_limit (hz : ∀ i, Sample.Valid E (z i))
    (ht : Tendsto (Sample.depth ∘ z) atTop atTop) (r : ℝ) :
    Tendsto (fun i => wallRatio r (z i).j) atTop (𝓝 r) := by
  have hj : Tendsto (fun i => ((z i).j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have h := (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp hj)).const_mul r
  rw [mul_one] at h
  exact h

theorem wallRatio_mem (hz : ∀ i, Sample.Valid E (z i))
    (ht : Tendsto (Sample.depth ∘ z) atTop atTop) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ i in atTop, wallRatio r (z i).j ∈
      Icc (exp (-(c * atStep E (z i)))) (exp (c * atStep E (z i))) := by
  have hv := wallRatio_limit hz ht r
  have hh := (tendsto_atStep hz ht).const_mul_atTop hc
  filter_upwards [(tendsto_exp_neg_atTop_nhds_zero.comp hh).eventually_le_const (half_pos hr),
    hv.eventually_const_le (half_lt_self hr), hv.eventually_le_const (lt_add_one r),
    (tendsto_exp_atTop.comp hh).eventually_ge_atTop (r + 1)] with i h₁ h₂ h₃ h₄
  exact ⟨h₁.trans h₂, h₃.trans h₄⟩

theorem wallRatio_allowance (hz : ∀ i, Sample.Valid E (z i))
    (ht : Tendsto (Sample.depth ∘ z) atTop atTop) (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0))
    (hB : 0 < B) (hr : 0 < r) :
    ∀ᶠ i in atTop,
      let a := wallRatio r (z i).j
      B * (a ^ 3)⁻¹ * max (a ^ (z i).ν) (a ^ (-(z i).ν)) ≤ 2 * B / r ^ 3 := by
  have ha := wallRatio_limit hz ht r
  have hh := (ha.rpow hv (Or.inl hr.ne')).max (ha.rpow hv.neg (Or.inl hr.ne'))
  have hp := (((ha.pow 3).inv₀ (pow_ne_zero _ hr.ne')).const_mul B).mul hh
  rw [neg_zero, rpow_zero, max_self, mul_one, ← div_eq_mul_inv] at hp
  exact hp.eventually_le_const (by
    rw [two_mul, add_div]
    exact lt_add_of_pos_right _ (div_pos hB (pow_pos hr _)))

theorem primitive_error (hz : ∀ i, Sample.Valid E (z i))
    (ht : Tendsto (Sample.depth ∘ z) atTop atTop) (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0))
    (hc : 0 < c) :
    Tendsto (fun i => exp (-(c * atStep E (z i))) / Sample.size E (z i)) atTop (𝓝 0) := by
  have hm := (tendsto_atStep hz ht).const_mul_atTop (half_pos hc)
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (exp_pos _).le (hz i).size_pos.le)
    ?_ (tendsto_exp_neg_atTop_nhds_zero.comp hm)
  filter_upwards [eventual_allowance (half_pos hc) hz ht hv] with i hi
  rw [div_le_iff₀ (hz i).size_pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (exp_pos _).le)
  change exp _ ≤ exp _ * exp _
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

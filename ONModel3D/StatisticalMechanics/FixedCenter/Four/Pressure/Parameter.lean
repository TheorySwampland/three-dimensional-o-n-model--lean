module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Definition

/-! Scale bounds and the two magnetization ranges for the variance estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open Set Moderate

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

variable (w : Window β a b k u s h)
include w

theorem Window.width_le : s ≤ u ^ (16 : ℝ) :=
  w.width.trans (Real.rpow_le_rpow_of_exponent_ge w.pos w.small (by norm_num [Q]))

theorem Window.hle (h₁ : u ≤ 1 / 8) : h ≤ u ^ (16 : ℝ) := by
  have hu := w.pos
  have hu' := w.small
  have h1 := (mul_le_mul_of_nonneg_left w.low w.hpos.le).trans w.product
  have h2 : u ^ Q ≤ u ^ (16 : ℝ) * u ^ 2 * u := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu, ← Real.rpow_add_one hu.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num [Q])
  apply le_of_mul_le_mul_right _ (by positivity : 0 < u ^ 2 / 4)
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ u ^ (16 : ℝ) * u ^ 2 by positivity)]

theorem Window.lower_range (hm : level β a b k s h ≤ u ^ (1.6 : ℝ)) :
    ∃ α ∈ Icc (1.6 : ℝ) 2, u ^ α / 4 ≤ level β a b k s h ∧ level β a b k s h ≤ u ^ α := by
  have hu := w.pos
  have hc : Continuous (fun α : ℝ => u ^ α) := continuous_const.rpow continuous_id
    fun _ => Or.inl hu.ne'
  rcases le_total (level β a b k s h) (u ^ (2 : ℝ)) with h1 | h1
  · exact ⟨2, ⟨by norm_num, le_rfl⟩, by simpa using w.low, h1⟩
  obtain ⟨α, hα, e⟩ := intermediate_value_Icc' (by norm_num : (1.6 : ℝ) ≤ 2)
    hc.continuousOn (show level β a b k s h ∈ Icc _ _ from ⟨h1, hm⟩)
  exact ⟨α, hα, e ▸ by linarith [w.mpos], e.ge⟩

theorem Window.upper_range (hm : u ^ (1.6 : ℝ) ≤ level β a b k s h) :
    ∃ α ∈ Icc (1 : ℝ) 1.6, u ^ α ≤ level β a b k s h ∧ level β a b k s h ≤ 2 * u ^ α := by
  have hu := w.pos
  have hc : Continuous (fun α : ℝ => u ^ α) := continuous_const.rpow continuous_id
    fun _ => Or.inl hu.ne'
  rcases le_total (u ^ (1 : ℝ)) (level β a b k s h) with h1 | h1
  · exact ⟨1, ⟨le_rfl, by norm_num⟩, h1, by simpa using w.high⟩
  obtain ⟨α, hα, e⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 1.6)
    hc.continuousOn (show level β a b k s h ∈ Icc _ _ from ⟨hm, h1⟩)
  exact ⟨α, hα, e.le, e ▸ by linarith [w.mpos]⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end

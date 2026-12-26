module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Error

/-! A common neighborhood at each returning radius controls both
two-point readings. This allows the four-point bound to be centered
and measured using the actual reading at the first displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation

private theorem restore_scale {b g ε δ t x y : ℝ} (ht : 0 < t)
    (h : δ + |b*g^2 - b*(x/t)^2| ≤ ε*(x/t)^2 ∧
      |y/t - x/t| ≤ ε*(x/t) ∧ y/t ≤ 16*(x/t)) :
    t^2*δ + |t^2*(b*g^2) - b*x^2| ≤ ε*x^2 ∧ |y-x| ≤ ε*x ∧ y ≤ 16*x := by
  have ha (a : ℝ) : |a| * t^2 = |a * t^2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have h₁ := mul_le_mul_of_nonneg_right h.1 (sq_nonneg t)
  rw [add_mul, ha, sub_mul, mul_assoc b ((x/t)^2), mul_assoc ε,
    div_pow, div_mul_cancel₀ _ (sq_pos_of_pos ht).ne', mul_comm δ, mul_comm (b*g^2)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h.2.1 ht.le
  rw [← sub_div, abs_div, abs_of_pos ht, div_mul_cancel₀ _ ht.ne',
    mul_assoc, div_mul_cancel₀ _ ht.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h.2.2 ht.le
  rw [div_mul_cancel₀ _ ht.ne', mul_assoc, div_mul_cancel₀ _ ht.ne'] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem nearby_return_at {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} (h : SelectedAt ν S z μ Γ q) {θ : Point 2} {b ε : ℝ}
    (ht : 0 ≠ θ) (hθ : reading μ 2 0 θ = b * Γ.kernel 0 θ ^ 2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v w : Point 2,
      dist v (r • θ) < r*δ → dist w (r • θ) < r*δ →
      Estimate q.main ν z [0,0] [v,w] (b * Γ.kernel 0 v ^ 2) (ε * Γ.kernel 0 v ^ 2) ∧
      |Γ.kernel 0 w - Γ.kernel 0 v| ≤ ε * Γ.kernel 0 v ∧
      Γ.kernel 0 w ≤ 16 * Γ.kernel 0 v := by
  obtain ⟨η,hη,he⟩ := return_error (b := b) (Ring.Control.kernel_pos Γ ht) hε
  obtain ⟨ρ,hρ,h₁⟩ := return_one_at h ht hη
  obtain ⟨σ,hσ,h₂⟩ := return_two_at h ht hη
  refine ⟨min ρ σ,lt_min hρ hσ,?_⟩
  filter_upwards [q.radial_pos,h₁,h₂] with r hr ha hb v w hv hw
  have hρ' := mul_le_mul_of_nonneg_left (min_le_left ρ σ) hr.le
  have hσ' := mul_le_mul_of_nonneg_left (min_le_right ρ σ) hr.le
  obtain ⟨hd,hv',hw'⟩ := restore_scale (Γ.positive hr)
    (he (ha v (hv.trans_le hρ')) (ha w (hw.trans_le hρ')))
  have hr₂ := hb v w (hv.trans_le hσ') (hw.trans_le hσ')
  rw [hθ] at hr₂
  obtain ⟨κ,hκ,hest⟩ := hr₂
  refine ⟨⟨κ,hκ,fun P N hi hP hN => ?_⟩,hv',hw'⟩
  exact (abs_sub_le _ (Γ.radial r ^ 2 * (b * Γ.kernel 0 θ ^ 2)) _).trans
    ((add_le_add (hest P N hi hP hN) le_rfl).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

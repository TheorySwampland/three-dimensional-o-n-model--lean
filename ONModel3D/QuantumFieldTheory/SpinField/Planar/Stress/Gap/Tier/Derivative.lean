module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Smooth

/-! # The derivative of a tangential Gaussian average at the wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Chart

variable {a : Space} {q r : ℝ} {g : Space → ℝ} (c : Chart a)

theorem integral_zero_row (h : Growth q g) (hr : 0 < r) (hq : q < 1) :
    Integrable (fun z => heat r z * c.row g 0 z) := by
  obtain ⟨B,_,hb⟩ := h.bound
  have hi : Integrable (fun z : Plane => heat r z + ‖z‖ ^ (-2*q) * heat r z) :=
    (heat_integrable (by decide) hr).add (radial_integrable (by decide) hr (by push_cast; linarith))
  have ht : Continuous (c.pt 0) := c.cont.comp (continuous_const.prodMk continuous_id)
  refine (hi.const_mul B).mono' ((continuous_heat r).measurable.mul
    (h.measurable.comp ht.measurable)).aestronglyMeasurable ?_
  filter_upwards [volume.ae_ne (0 : Plane)] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos _ _)]
  have he : ‖c.pt 0 z‖ = ‖z‖ := by
    nlinarith [c.norm_sq 0 z, norm_nonneg (c.pt 0 z), norm_nonneg z]
  have hb' := hb _ (c.ne_of_tangent 0 hz)
  rw [he] at hb'
  exact (mul_le_mul_of_nonneg_left hb' (heat_pos r z).le).trans_eq (by ring)

private theorem majorant (hr : 0 < r) (hq : q < 1/2) (B : ℝ) :
    Integrable (fun z : Plane => heat r z * (B * (1 + ‖z‖^6 + ‖z‖ ^ (-2*q-1)))) := by
  have h₀ : Integrable (heat (E := Plane) r) := heat_integrable (by decide) hr
  have h₁ : Integrable (fun z : Plane => ‖z‖^6 * heat r z) := by
    simpa only [Real.rpow_natCast] using radial_integrable (d := 2) (by decide) hr
      (show -(↑(2:ℕ) : ℝ) < ↑(6:ℕ) by norm_num)
  have h₂ : Integrable (fun z : Plane => ‖z‖ ^ (-2*q-1) * heat r z) :=
    radial_integrable (by decide) hr (by push_cast; linarith)
  exact (((h₀.add h₁).add h₂).const_mul B).congr (.of_forall fun z => by
    simp only [Pi.add_apply]
    ring)

theorem probe_deriv_zero (h : Slice q a g) (he : ∀ x, g (-x) = g x)
    (hd : Regular q g) (hr : 0 < r) (hq : q < 1/2) :
    HasDerivAt (fun t => probe r (c.row g t)) 0 0 := by
  let F (t : ℝ) (z : Plane) := heat r z * c.row g t z
  let D (t : ℝ) (z : Plane) := heat r z * fderiv ℝ g (c.pt t z) a
  have h₀ : D 0 =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [volume.ae_ne (0 : Plane)] with z hz
    simp only [D, c.row_deriv_zero h he hd hz, mul_zero]
  obtain ⟨B,_,hb⟩ := c.row_deriv_bound hd h.nonneg
  have hF : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume := by
    refine .of_forall fun t => ?_
    have ht : Continuous (c.pt t) := c.cont.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_heat r).measurable.mul
      (h.measurable.comp ht.measurable)).aestronglyMeasurable
  have hD : ∀ᵐ z ∂volume, ∀ t ∈ Icc (-1:ℝ) 1, ‖D t z‖ ≤
      heat r z * (B * (1 + ‖z‖^6 + ‖z‖ ^ (-2*q-1))) := by
    filter_upwards [volume.ae_ne (0 : Plane)] with z hz
    intro t ht
    simp only [D, norm_mul, Real.norm_eq_abs, abs_of_pos (heat_pos r z)]
    exact mul_le_mul_of_nonneg_left (hb z hz t (abs_le.mpr ht)) (heat_pos _ _).le
  have h' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Icc_mem_nhds neg_one_lt_zero zero_lt_one) hF
    (c.integral_zero_row h.toGrowth hr (by linarith))
    (aestronglyMeasurable_const.congr h₀.symm) hD (majorant hr hq B)
    ((volume.ae_ne (0 : Plane)).mono fun z hz t _ =>
      (c.row_deriv hd hz t).const_mul (heat r z))).2
  rw [integral_congr_ae h₀, integral_zero] at h'
  exact h'

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end

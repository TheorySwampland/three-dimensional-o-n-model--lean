module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Compare the sector mean with the endpoint at two nested
apertures. The endpoint itself can be discontinuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power.Jump

variable {M U : ℝ → ℝ → ℝ → ℝ} {B p v a : ℝ}

/-- On the new part of the averaging interval the endpoint is an upper bound. -/
theorem scale (h : Sector M U B) (hv : v ∈ Ioc 0 B) (ha : a ∈ Ioc 0 1) (x y : ℝ) :
    M v x y ≤ a * M (a*v) x y + (1-a) * U v x y := by
  have hp := mul_pos ha.1 hv.1
  have hl := mul_le_of_le_one_left hv.1.le ha.2
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le).mp (h.integrable x y)
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr
    (hi.mono_set (Ioc_subset_Ioc le_rfl (hl.trans hv.2)))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
    (hi.mono_set (Ioc_subset_Ioc hp.le hv.2))
  have hh := intervalIntegral.integral_mono_on hl hi₂ (intervalIntegrable_const (c := U v x y))
    (fun u hu => h.monotone x y ⟨hp.trans_le hu.1, hu.2.trans hv.2⟩ hv hu.2)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (hi₁.trans hi₂) hi₁,
    ← h.mean _ hv, ← h.mean _ ⟨hp, hl.trans hv.2⟩] at hh
  apply le_of_mul_le_mul_left _ hv.1
  linarith only [hh]

/-- The endpoint excess at an aperture is covered by its jump from
the half aperture and half of the excess there. -/
theorem half (h : Sector M U B) (hv : v ∈ Ioc 0 B) (x y : ℝ) :
    U v x y - M v x y ≤ U v x y - U (v/2) x y +
      1/2 * (U (v/2) x y - M (v/2) x y) := by
  have hh := h.upper (half_pos hv.1) (by linarith only [hv.2]) x y
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  linarith only [hh]

/-- Endpoint integrability follows from the admissibility of the
inner average and the order of the real-angle readings. -/
theorem integrable (h : Sector M U B) (hp : 0 < p) (hi : Inner M (law p) B)
    (hv : v ∈ Ioc 0 B) (x y : ℝ) : Integrable (fun r => U (v*r) x y) (law p) := by
  let _ := probability hp
  have hs := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le).mp (h.integrable x y)
  have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1.le).mpr
    (hs.mono_set (Ioc_subset_Ioc le_rfl hv.2))
  have ht := hw.comp_mul_left (c := v)
  rw [zero_div, div_self hv.1.ne'] at ht
  have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ht
  have hac : law p ≪ volume.restrict (Ioc (0 : ℝ) 1) := withDensity_absolutelyContinuous _ _
  refine ((hi.integrable v hv x y).abs.add (integrable_const |U v x y|)).mono'
    (hm.aestronglyMeasurable.mono_ac hac) ?_
  filter_upwards [hi.support] with r hr
  have hl := mul_le_of_le_one_right hv.1.le hr.2
  have he : v*r ∈ Ioc 0 B := ⟨mul_pos hv.1 hr.1, hl.trans hv.2⟩
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.mpr ⟨by linarith only [h.lower he x y, neg_le_abs (M (v*r) x y), abs_nonneg (U v x y)],
    by linarith only [h.monotone x y he hv hl, le_abs_self (U v x y), abs_nonneg (M (v*r) x y)]⟩

end Power.Jump

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end

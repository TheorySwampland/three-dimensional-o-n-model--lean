module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Jensen
import Mathlib.Tactic.Linarith

/-! At zero drift there is a common scale at which the original
window has zero drift. The tangent deficit also forces the contact
mass to vanish, prior to any classification of the spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open MeasureTheory Set Filter

variable {ρ : Measure ℝ} [SFinite ρ] {F : ℝ → ℝ} {c : ℝ}

namespace Density

private theorem swap (h : Density F) (hm : Moment ρ) (s : ℝ) :
    (∫ v, (∫ x in Iic s, component F x v) ∂ρ) =
      ∫ x in Iic s, Real.exp (F x) * drift ρ F x := by
  rw [← integral_integral_swap (h.joint hm s)]
  simp only [component, integral_const_mul, drift]

private theorem weighted (h : Density F) (hm : Moment ρ) (s : ℝ) :
    IntegrableOn (fun x => Real.exp (F x) * drift ρ F x) (Iic s) := by
  have hi := (h.joint hm s).integral_prod_left
  simpa only [Function.uncurry, component, integral_const_mul, drift, IntegrableOn] using! hi

/-- The inner integral is taken over all earlier logarithmic radii,
with the original mass density as its weight. -/
theorem drift_transfer (h : Density F) (hc : 0 ≤ c) (hm : Moment ρ)
    (hn : ∀ x, 0 ≤ drift ρ F x) (s : ℝ) :
    0 ≤ drift ρ (potential c F) s ∧
    (drift ρ (potential c F) s = 0 → c = 0 ∧ ∃ x ≤ s, drift ρ F x = 0) := by
  let V := potential c F
  let lo := fun v => ∫ x in Iic s, component F x v
  let hi := fun v => total c F s * jump V s v
  have hlo : Integrable lo ρ := (h.joint hm s).integral_prod_right
  have hhi : Integrable hi ρ := ((h.regular hc).deriv hm s).1.const_mul _
  have hle (v : ℝ) : lo v ≤ hi v :=
    (le_add_of_nonneg_right (mul_nonneg hc (excess_nonneg _))).trans (h.jensen hc s v)
  have hu : (∫ v, hi v ∂ρ) = total c F s * drift ρ V s := integral_const_mul _ _
  have hp (x : ℝ) : 0 ≤ Real.exp (F x) * drift ρ F x :=
    mul_nonneg (Real.exp_pos _).le (hn x)
  have hl : 0 ≤ ∫ v, lo v ∂ρ := (integral_nonneg hp).trans_eq (h.swap hm s).symm
  have ht := h.total_pos hc s
  have hb := integral_mono hlo hhi hle
  refine ⟨nonneg_of_mul_nonneg_right ((hl.trans hb).trans_eq hu) ht, fun hz => ?_⟩
  have hz' : (∫ v, hi v ∂ρ) = 0 := hu.trans (by rw [show drift ρ V s = 0 from hz, mul_zero])
  have hlz := le_antisymm (hb.trans_eq hz') hl
  constructor
  · by_contra hc'
    have he := (integral_eq_iff_of_ae_le hlo hhi (Eventually.of_forall hle)).mp
      (hlz.trans hz'.symm)
    have hs : StrictMono V := strictMono_of_deriv_pos fun x => (h.potential_range hc x).1
    apply hm.positive.ne'
    apply integral_eq_zero_of_ae
    filter_upwards [he] with v hv
    have hv' : v = 0 := by
      by_contra hv'
      have hne : V (s + v) - V s ≠ 0 :=
        sub_ne_zero.mpr (hs.injective.ne (by simpa using hv'))
      have hx := mul_pos (lt_of_le_of_ne hc (Ne.symm hc')) (excess_pos hne)
      exact (lt_of_lt_of_le (lt_add_of_pos_right (lo v) hx) (h.jensen hc s v)).ne hv
    simp [hv']
  · have he := (integral_eq_zero_iff_of_nonneg hp (h.weighted hm s)).mp
      ((h.swap hm s).symm.trans hlz)
    have : NeZero (volume.restrict (Iic s)) := by simp [neZero_iff, Measure.restrict_eq_zero]
    obtain ⟨x, hx, hx'⟩ := (he.and (ae_restrict_mem measurableSet_Iic)).exists
    exact ⟨x, hx', (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'⟩

end Density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

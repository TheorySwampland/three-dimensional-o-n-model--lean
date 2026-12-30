module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Variation
import UniqueCFT.Conformal.ObservationBoundJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Positivity

/-! The Jacobian cancels the moving weight of the second insertion.
Each integration covers the whole chart up to its null pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open UniqueCFT.Observation (specialDifferential hasFDerivAt_specialMap abs_det_specialDifferential)

theorem denominator_ae (q : Point 2) (u : ℝ) :
    ∀ᵐ z ∂volume, 0 < denominator q z u :=
  Cap.ae_chart ((Cap.chord_range (u • q)).mono fun _ h => denominator_pos h.2)

private theorem image_path (q : Point 2) (u : ℝ) :
    (fun z => path q z u) '' {z | 0 < denominator q z u} =
      {w | 0 < denominator q w (-u)} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (inv_pos.mpr hz).trans_eq (denominator_reverse hz).symm
  · intro hw
    refine ⟨path q w (-u), ?_, ?_⟩
    · have he := denominator_reverse hw
      rw [neg_neg] at he
      exact (inv_pos.mpr hw).trans_eq he.symm
    · simpa only [neg_neg] using path_reverse hw

theorem integral_path (q : Point 2) (u : ℝ) (f : Point 2 → ℝ) :
    (∫ z, (denominator q z u)⁻¹ ^ 3 * f (path q z u)) = ∫ w, f w := by
  let S (v : ℝ) := {z | 0 < denominator q z v}
  let b := (-(u / 4)) • q
  have hs : MeasurableSet (S u) := by
    have hc : Continuous (fun z => denominator q z u) := by
      simp only [denominator_special, UniqueCFT.specialDenom, UniqueCFT.sqLength, dotProduct]
      fun_prop
    exact measurableSet_lt measurable_const hc.measurable
  have hv (v : ℝ) : (volume : Measure (Point 2)).restrict (S v) = volume :=
    Measure.restrict_eq_self_of_ae_mem (denominator_ae q v)
  have him : UniqueCFT.specialMap b '' S u = S (-u) := by
    simpa only [S, b, path_special] using image_path q u
  have hp (z : Point 2) (hz : z ∈ S u) : 0 < UniqueCFT.specialDenom b z := by
    rw [← denominator_special]
    exact hz
  have hj : InjOn (UniqueCFT.specialMap b) (S u) :=
    fun x hx y hy => UniqueCFT.specialMap_injective (hp x hx) (hp y hy)
  have he := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Point 2)) hs
    (fun z hz => (hasFDerivAt_specialMap (hp z hz)).hasFDerivWithinAt) hj f
  simp only [him, hv, smul_eq_mul] at he
  refine (integral_congr_ae ?_).trans he.symm
  filter_upwards [denominator_ae q u] with z hz
  rw [abs_det_specialDifferential (hp z hz), denominator_special, path_special]

theorem integral_cubic (q : Point 2) (u : ℝ)
    {f g : Point 2 → ℝ}
    (h : ∀ z, 0 < denominator q z u →
      f (path q z u) = denominator q z u ^ 3 * g z) :
    (∫ w, f w) = ∫ z, g z := by
  rw [← integral_path q u]
  refine integral_congr_ae ?_
  filter_upwards [denominator_ae q u] with z hz
  rw [h z hz, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 3 hz.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end

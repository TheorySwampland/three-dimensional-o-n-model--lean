module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Split volume into the two physical half-slabs in the order of the transverse coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation

private def coords : ℝ × ℂ ≃ᵐ Point 2 :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (MeasurableEquiv.arrowCongr' (Equiv.swap (0 : Fin 3) 2) (MeasurableEquiv.refl ℝ))

private theorem coords_apply (p : ℝ × ℂ) : coords p = point p.1 p.2 := by
  funext i
  fin_cases i <;> rfl

private theorem preserves : MeasurePreserving coords volume volume :=
  (volume_preserving_arrowCongr' (Equiv.swap (0 : Fin 3) 2) (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id _)).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi))

theorem halves (s : ℝ) {a : ℝ} (ha : 0 < a) {f : Point 2 → ℝ} (hi : Integrable f)
    (hz : ∀ t z, a ≤ |t-s| → f (point t z) = 0) :
    (∫ y, f y) =
      (∫ τ in Ioc 0 a, ∫ z : ℂ, f (point (s-τ) z)) +
      (∫ τ in Ioc 0 a, ∫ z : ℂ, f (point (s+τ) z)) := by
  let g (t : ℝ) := ∫ z, f (point t z)
  have hi' : Integrable (fun p : ℝ × ℂ => f (point p.1 p.2)) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod,Function.comp_def,coords_apply] using
      preserves.integrable_comp_of_integrable hi
  have hg : Integrable g := hi'.integral_prod_left
  have he : (∫ y, f y) = ∫ t, g t := by
    rw [← preserves.integral_comp' f,Measure.volume_eq_prod]
    simp only [coords_apply]
    exact integral_prod _ hi'
  change _ = (∫ τ in Ioc 0 a, g (s-τ)) + (∫ τ in Ioc 0 a, g (s+τ))
  rw [he,← intervalIntegral.integral_of_le ha.le,← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_zero,add_zero,intervalIntegral.integral_add_adjacent_intervals
      hg.intervalIntegrable hg.intervalIntegrable,intervalIntegral.integral_of_le (by linarith)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have ht' : a ≤ |t - s| := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact ht ⟨by linarith,by linarith⟩
  exact integral_eq_zero_of_ae (.of_forall fun z => hz _ _ ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end

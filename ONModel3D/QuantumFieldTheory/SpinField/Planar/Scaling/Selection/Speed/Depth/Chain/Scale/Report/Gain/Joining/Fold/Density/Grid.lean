module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Use the original half-open cubic cells and physical volume. On every finite region this integral equals the site sum exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset Critical MeasureTheory QFTInfra.Foundation
open scoped Classical

variable (a : Spacing) (S : Finset Site) (f : Site → ℝ)

def paint (x : Point 2) : ℝ :=
  ∑ c ∈ S, (Critical.cell a c).indicator (fun _ => (a.val⁻¹)^3 * f c) x

theorem paint_apply (x : Point 2) :
    paint a S f x = if Collision.cell a x ∈ S then (a.val⁻¹)^3 * f (Collision.cell a x) else 0 := by
  have he (c : Site) : x ∈ Critical.cell a c ↔ Collision.cell a x = c := Iff.rfl
  simp only [paint,Set.indicator,he,sum_ite_eq]

private theorem finite (c : Site) : volume (Critical.cell a c) ≠ ⊤ := by
  intro ht
  have he := Critical.volume_cell a c
  rw [ht,ENNReal.toReal_top] at he
  exact (pow_pos a.property 3).ne he

private theorem measurable (c : Site) : MeasurableSet (Critical.cell a c) :=
  (measurableSet_singleton c).preimage (Critical.measurable_translationSite a)

private theorem integrable (c : Site) :
    Integrable ((Critical.cell a c).indicator (fun _ => (a.val⁻¹)^3 * f c)) :=
  (integrableOn_const (finite a c)).integrable_indicator (measurable a c)

theorem paint_integrable : Integrable (paint a S f) :=
  integrable_finsetSum _ fun c _ => integrable a f c

theorem paint_integral : (∫ x, paint a S f x) = ∑ c ∈ S, f c := by
  unfold paint
  rw [integral_finsetSum _ fun c _ => integrable a f c]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator (measurable a c),setIntegral_const,Measure.real_def,
    Critical.volume_cell,smul_eq_mul,inv_pow,mul_inv_cancel_left₀ (pow_pos a.property 3).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end

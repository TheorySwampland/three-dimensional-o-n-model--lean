module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Triple
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Identify the volume integral in three dimensions with the three scalar integrations in sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis

open QFTInfra.Foundation (Point)
open MeasureTheory Set Filter Metric
open scoped Topology

variable {μ : Measure (Point 2)} {D : Fin 7 → Point 2 → Point 2 → ℝ}
    {K : Point 2 → Point 2 → ℝ} {x w z : Point 2} {A : ℝ}

def chart : ℝ × ℝ × ℝ ≃ᵐ Point 2 :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo
    (fun _ : Fin 2 => ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 0).symm

theorem chart_apply (a b c : ℝ) : chart (a,b,c) = triple a b c := by
  apply ext <;> rfl

theorem preserving : MeasurePreserving chart volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 0).symm.comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm)

theorem ordered {f : Point 2 → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∫ a, ∫ b, ∫ c, f (triple a b c) := by
  have hi : Integrable (fun p : ℝ × ℝ × ℝ => f (chart p))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    preserving.integrable_comp_of_integrable hf
  rw [← preserving.integral_comp' f]
  change (∫ p : ℝ × ℝ × ℝ, f (chart p) ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with a ha
  change Integrable (fun p : ℝ × ℝ => f (chart (a,p))) (volume.prod volume) at ha
  change (∫ p : ℝ × ℝ, f (chart (a,p)) ∂volume.prod volume) = _
  rw [integral_prod _ ha]
  simp only [chart_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reading
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual jump measure and its positive finite second moment.
The angular integration can be performed last for every integrable
jump, as required by the fixed-angle estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set

def law : Measure ℝ := (angle.prod volume).map (fun p => shift p.1 p.2)

instance : SFinite law := by unfold law; infer_instance

theorem integrable_law {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f law ↔ Integrable (fun p => f (shift p.1 p.2)) (angle.prod volume) :=
  integrable_map_measure hf.aestronglyMeasurable measurable_shift.aemeasurable

theorem integral_law {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f law) :
    (∫ v, f v ∂law) = average (fun c => ∫ x, f (shift c x)) := by
  rw [law, integral_map measurable_shift.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ ((integrable_law hf).mp hi), integral_angle]

theorem square_integrable : Integrable (fun v => v ^ 2) law := by
  rw [integrable_law (by fun_prop)]
  refine (integrable_prod_iff (measurable_shift.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ shift_integrable, (integrable_const energy).congr ?_⟩
  filter_upwards [interior] with c hc
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
  exact (shift_energy (Ioo_subset_Icc_self hc)).symm

theorem square_integral : (∫ v, v ^ 2 ∂law) = energy := by
  rw [integral_law (by fun_prop) square_integrable, ← integral_angle]
  have he : (fun c => ∫ x, shift c x ^ 2) =ᵐ[angle] fun _ => energy :=
    interior.mono fun _ hc => shift_energy (Ioo_subset_Icc_self hc)
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]

theorem moment : Moment law := by
  refine ⟨square_integrable, ?_⟩
  rw [mass, integral_div, square_integral]
  exact half_pos energy_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end

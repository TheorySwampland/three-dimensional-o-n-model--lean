module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Product
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Scale only the outer two slots. The Jacobian cancels exactly the
two mass-preserving normalizations in the outer dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)


variable {r : ℝ}

def stretch (r : ℝ) : Layout → Layout := Prod.map (r • ·) id

theorem stretch_map (hr : 0 < r) :
    Measure.map (stretch r) volume = ENNReal.ofReal ((r^6)⁻¹) • (volume : Measure Layout) := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ Plane = 6 := by
    change Module.finrank ℝ (Fin 2 → Point 2) = 6
    rw [Module.finrank_pi_fintype]
    norm_num [Point]
  change Measure.map (Prod.map (fun x : Plane => r • x) (id : Plane → Plane))
      (volume.prod volume) = ENNReal.ofReal ((r^6)⁻¹) • (volume.prod volume)
  have hm : Measurable (fun x : Plane => r • x) := continuous_const_smul r |>.measurable
  rw [← Measure.map_prod_map _ _ hm measurable_id,Measure.map_id,
    Measure.map_addHaar_smul volume hr.ne',hd,abs_of_pos (by positivity : 0 < (r^6)⁻¹),
    Measure.prod_smul_left]

theorem stretch_integral (hr : 0 < r) {F : Layout → ℝ} (hf : Integrable F) :
    Integrable (fun w => r^6 * F (stretch r w)) ∧
      (∫ w, r^6 * F (stretch r w)) = ∫ w, F w := by
  have hm : Measurable (stretch r) := by unfold stretch; fun_prop
  have hh : Integrable F (Measure.map (stretch r) volume) := by
    rw [stretch_map hr]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨((integrable_map_measure hh.aestronglyMeasurable hm.aemeasurable).mp hh).const_mul _,?_⟩
  rw [integral_const_mul,← integral_map hm.aemeasurable hh.aestronglyMeasurable,stretch_map hr,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0 ≤ (r^6)⁻¹),smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : r^6 ≠ 0)]

theorem density_scale (A : Dipole) (u : Plane) (hr : 0 < r) :
    density (A.scale r) (r • u) = (r^6)⁻¹ * density A u := by
  simp only [density,Dipole.scale,Pi.smul_apply,resize_apply _ hr,inv_smul_smul₀ hr.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end

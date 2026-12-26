module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Shift

/-! At separation zero, the harmonic word uses unit magnetic factors.
Repeated lattice sites remain distinct labels in the two finite products. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel

open NonGaussian
open NonGaussian.Harmonic (Label)

theorem sites_eq_kernel (ν : State) (t : ℝ) {k : ℕ} (u v : Fin k → Site) :
    sites ν t u v = t ^ (k+k) * Harmonic.kernel ν 0
      (Sum.elim (fun _ : Fin k => Label.plus) (fun _ : Fin k => Label.minus))
      (Sum.elim u v) := by
  have hz : Threshold.axial ν 0 = 1 := by
    simpa [Threshold.axial] using (show twoPoint ν 0 = 1 from
      StatisticalMechanics.PhaseDiagram.spinTwoPoint_zero ν)
  simp only [sites, siteMoment_re, Harmonic.kernel, Harmonic.norm, Harmonic.scale,
    Harmonic.value, Harmonic.product, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Label.unit, Label.atom, hz, Real.sqrt_one, Finset.prod_const_one, mul_one, inv_one,
    Bridge.Arm.labels, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    Finset.prod_inv_distrib, div_eq_mul_inv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel

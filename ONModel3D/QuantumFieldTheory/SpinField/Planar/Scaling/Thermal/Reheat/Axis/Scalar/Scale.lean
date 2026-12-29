module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation.Probe.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz.Gram

/-! Dilate the magnetic probes in the same lattice column. Transport
the divergence readings, integrate along the positive ray, and use
the actual probe Gram forms to compare the two vacuum norms. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical MeasureTheory Set
open scoped InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C r t D D' : ℝ}
    {B : Reflection Q} {B' : Reflection (action (Real.log r) Q)} {F F' : Entries}
    (h : Bounds B F D) (h' : Bounds B' F' D')

theorem Bounds.leg_rescaled (hr : 0 < r) (hd : ∀ u > (0:ℝ), ∀ p : Probe, divergence F' u p =
      ((r^4 * factor Q r p : ℝ):ℂ) * divergence F (r*u) (p.dilate r hr))
    (ht : 0 < t) (p : Probe) :
    ⟪h'.leg t,B'.vector p⟫_ℂ =
      ⟪((r^3:ℝ):ℂ) • h.leg (r*t),(factor Q r p : ℂ) • B.vector (p.dilate r hr)⟫_ℂ := by
  rw [h'.leg_read ht,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    h.leg_read (mul_pos hr ht)]
  have he : (∫ u in Ioi t, divergence F' u p) =
      ∫ u in Ioi t, ((r^4 * factor Q r p : ℝ):ℂ) * divergence F (r*u) (p.dilate r hr) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => hd u (ht.trans hu) p
  rw [he,integral_const_mul,integral_comp_mul_left_Ioi (fun u => divergence F u (p.dilate r hr)) _ hr,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

theorem Bounds.norm_rescaled (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hr : 0 < r)
    (hd : ∀ u > (0:ℝ), ∀ p : Probe, divergence F' u p =
      ((r^4 * factor Q r p : ℝ):ℂ) * divergence F (r*u) (p.dilate r hr)) (ht : 0 < t) :
    ‖h'.leg t‖ = r^3 * ‖h.leg (r*t)‖ := by
  have hp := (hg.orbit hη hc hC hS hQ).strict.positive r hr
  have he := norm_eq_on_relabel (v := B'.vector) (w := B.vector)
    (Probe.surjective_dilate r hr) (factor_pos hp) (h'.leg_mem ht)
    (B.span.smul_mem ((r^3:ℝ):ℂ) (h.leg_mem (mul_pos hr ht)))
    (Reflection.gram_dilate hS hg hη hc hC hQ r hr B B')
    (h.leg_rescaled h' hr hd ht)
  rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ r^3)] at he

theorem Bounds.amplitude_rescaled (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hr : 0 < r)
    (hd : ∀ u > (0:ℝ), ∀ p : Probe, divergence F' u p =
      ((r^4 * factor Q r p : ℝ):ℂ) * divergence F (r*u) (p.dilate r hr)) :
    ‖h.leg (r/2)‖^2 = (r^6)⁻¹ * h'.amplitude := by
  rw [amplitude,h.norm_rescaled h' hS hg hη hc hC hQ hr hd (by norm_num : (0:ℝ) < 1/2),
    mul_one_div,mul_pow,← pow_mul,show 3*2 = 6 by rfl,inv_mul_cancel_left₀ (pow_ne_zero 6 hr.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

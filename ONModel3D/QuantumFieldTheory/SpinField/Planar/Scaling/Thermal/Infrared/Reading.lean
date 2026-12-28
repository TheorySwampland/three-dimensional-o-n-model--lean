module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Dipole

/-! Identification of the two magnetic word readings with the exact
centered observable. No symmetry of the law is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory
open scoped ComplexConjugate

variable {P : FieldLaw 2}

private theorem re_pair (a b c d : ℂ) :
    (a * conj b).re * (c * conj d).re =
      ((a * c * conj (b * d)).re + (a * d * conj (b * c)).re) / 2 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem Dipole.integrable_read (h : HasProducts P) (H : Dipole) :
    Integrable H.read P.toMeasure := by
  simpa only [Dipole.read, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using! (integrable_word h [H.1] [H.2]).re

theorem Dipole.mean (h : HasProducts P) (H : Dipole) :
    ∫ ω, H.read ω ∂P.toMeasure = (moment P [H.1] [H.2]).re := by
  simpa only [moment, Dipole.read, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using! integral_re (integrable_word h [H.1] [H.2])

/-- The integral of the product, with no mean terms removed. -/
theorem Dipole.product (h : HasProducts P) (H A : Dipole) :
    Integrable (fun ω => H.read ω * A.read ω) P.toMeasure ∧
    (∫ ω, H.read ω * A.read ω ∂P.toMeasure) =
      ((moment P [H.1, A.1] [H.2, A.2]).re + (moment P [H.1, A.2] [H.2, A.1]).re) / 2 := by
  have hi := integrable_word h [H.1, A.1] [H.2, A.2]
  have hj := integrable_word h [H.1, A.2] [H.2, A.1]
  have hr := integral_re hi
  have hs := integral_re hj
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hi hj hr hs
  simp only [Dipole.read, re_pair, moment, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  exact ⟨(hi.re.add hj.re).div_const 2, by erw [integral_div, integral_add hi.re hj.re, hr, hs]; rfl⟩

/-- Center before taking the product. This identity applies at every
mesh and also to a limit of heated laws. -/
theorem dipoleCov_eq (h : HasProducts P) (H A : Dipole) :
    dipoleCov P H A =
      ∫ ω, (H.read ω - ∫ η, H.read η ∂P.toMeasure) * A.read ω ∂P.toMeasure := by
  simp only [sub_mul]
  rw [integral_sub (H.product h A).1 ((A.integrable_read h).const_mul _), integral_const_mul,
    (H.product h A).2, H.mean h, A.mean h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

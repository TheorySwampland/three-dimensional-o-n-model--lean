module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Polynomial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Polynomial
import Mathlib.MeasureTheory.Integral.Prod

/-! Under a single angular law each odd reading vanishes, even after
multiplication by the two real endpoint tests. The even readings are
ordinary Fourier coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Finite

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Four
open XY (Charge realTest imagTest re)
open Dose.Neutral.Replica

variable {V E I : Type} [Fintype V] [Fintype E] (q : E → Charge V) (B : E → ℝ)

abbrev cosine (p : Charge V) := realTest p 1

abbrev sine (p : Charge V) := imagTest p 1

omit [Fintype V] in
theorem product (p r : Charge V) :
    cosine p * cosine r = (1/2:ℝ) • (cosine (p*r) + cosine (p/r)) := by
  ext z
  simp only [cosine,realTest,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    ContinuousMap.add_apply,ContinuousMap.coe_mk,mul_one,smul_eq_mul,
    ContinuousMonoidHom.mul_apply,show (p/r) z = p z / r z from rfl,XY.real_mul,XY.real_div]
  ring

omit [Fintype V] in
theorem mixed (p r : Charge V) :
    cosine p * sine r = (1/2:ℝ) • (sine (p*r) - sine (p/r)) := by
  ext z
  simp only [cosine,sine,realTest,imagTest,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,ContinuousMap.coe_mk,mul_one,smul_eq_mul,
    ContinuousMonoidHom.mul_apply,show r⁻¹ z = (r z)⁻¹ from rfl,XY.re,XY.im,div_eq_mul_inv,
    Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  ring

theorem first (p : Charge V) : mean (Word.law q B) (cosine p) = XY.fourier q B p := by
  change (∫ θ, cosine p θ ∂Word.law q B) = _
  rw [Word.integral_law,XY.fourier_eq]

theorem second (p r : Charge V) :
    mean (Word.law q B) (cosine p * cosine r) = Compute.pair (XY.fourier q B) p r := by
  rw [product,map_smul,map_add,first,first,smul_eq_mul,Compute.pair]
  ring

theorem third (P Q r : Charge V) :
    mean (Word.law q B) (cosine P * cosine Q * cosine r) =
      Compute.triple (XY.fourier q B) P Q r := by
  rw [product,smul_mul_assoc,add_mul,map_smul,map_add,second,second,smul_eq_mul,Compute.triple]
  ring

theorem odd (p : Charge V) : mean (Word.law q B) (sine p) = 0 := by
  change (∫ θ, sine p θ ∂Word.law q B) = _
  rw [Word.integral_law,XY.angleAverage]
  simp only [sine,imagTest,ContinuousMap.coe_mk,mul_one,XY.imaginary_zero,zero_div]

theorem odd_pair (p r : Charge V) : mean (Word.law q B) (cosine p * sine r) = 0 := by
  rw [mixed,map_smul,map_sub,odd,odd,sub_zero,smul_zero]

theorem odd_triple (P Q r : Charge V) :
    mean (Word.law q B) (cosine P * cosine Q * sine r) = 0 := by
  rw [product,smul_mul_assoc,add_mul,map_smul,map_add,odd_pair,odd_pair,add_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Finite
end

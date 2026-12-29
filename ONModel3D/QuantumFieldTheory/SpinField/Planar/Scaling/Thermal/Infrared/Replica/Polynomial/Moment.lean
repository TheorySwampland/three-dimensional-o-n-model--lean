module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Polynomial.Angle
import Mathlib.MeasureTheory.Integral.Prod

/-! A joint real character factors into a cosine product and a sine
product. Multiplying by both endpoint differences keeps the former
and removes the latter after integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Finite

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Four
open XY (Charge realTest imagTest re)
open Dose.Neutral.Replica

variable {V E I : Type} [Fintype V] [Fintype E] (q : E → Charge V) (B : E → ℝ)

theorem independent (f g : C(V → Circle,ℝ)) :
    mean ((Word.law q B).prod (Word.law q B)) (cross f g) =
      mean (Word.law q B) f * mean (Word.law q B) g :=
  integral_prod_mul f g

theorem factor (f g h k : C(V → Circle,ℝ)) :
    mean ((Word.law q B).prod (Word.law q B)) (delta f * delta g * cross h k) =
      (mean (Word.law q B) (f*g*h) * mean (Word.law q B) k +
       mean (Word.law q B) (f*g*k) * mean (Word.law q B) h -
       mean (Word.law q B) (f*h) * mean (Word.law q B) (g*k) -
       mean (Word.law q B) (f*k) * mean (Word.law q B) (g*h)) / 4 := by
  have he : delta f * delta g * cross h k = (1/4:ℝ) •
      (cross (f*g*h) k + cross h (f*g*k) - cross (f*h) (g*k) - cross (g*h) (f*k)) := by
    ext z
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.sub_apply,smul_eq_mul,delta,cross,ContinuousMap.coe_mk]
    ring
  rw [he,map_smul,map_sub,map_sub,map_add,independent,independent,independent,independent,
    smul_eq_mul]
  ring

def together (r s : Charge V) : Reading V :=
  cross (cosine r) (cosine s) - cross (sine r) (sine s)

omit [Fintype V] in
theorem together_apply (r s : Charge V) (x y : V → Circle) :
    together r s (x,y) = re (r x * s y) := by
  simp only [together,cross,cosine,sine,realTest,imagTest,ContinuousMap.sub_apply,
    ContinuousMap.coe_mk,mul_one,XY.real_mul]

def moment (P Q : Charge V) : Reading V →ₗ[ℝ] ℝ :=
  (2:ℝ) • (mean ((Word.law q B).prod (Word.law q B))).comp
    (LinearMap.mul ℝ (Reading V) (difference P * difference Q))

theorem read (P Q r s : Charge V) :
    moment q B P Q (together r s) = Compute.entry (XY.fourier q B) P Q r s := by
  change 2 * mean ((Word.law q B).prod (Word.law q B)) (delta (cosine P) * delta (cosine Q) * together r s) = _
  rw [together,mul_sub,map_sub,factor,factor]
  simp only [third,first,second,odd,odd_pair,odd_triple,mul_zero,zero_add,sub_zero,Compute.entry]
  ring

theorem read_one (P Q : Charge V) :
    moment q B P Q 1 = Compute.entry (XY.fourier q B) P Q 1 1 := by
  rw [← read]
  have hh : together (1 : Charge V) 1 = 1 := by
    ext ⟨x,y⟩
    rw [together_apply]
    simp [XY.re]
  rw [hh]

theorem read_swap (P Q r s : Charge V) :
    moment q B P Q (together s r) = moment q B P Q (together r s) := by
  rw [read,read,Compute.entry,Compute.entry]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Finite
end

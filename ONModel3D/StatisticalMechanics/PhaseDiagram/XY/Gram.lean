module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison
public import ONModel3D.StatisticalMechanics.PhaseDiagram.KernelSchwarz
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! The Gram matrix of the doubled angle system in terms of the original
integer Fourier coefficients. The interactions are arbitrary characters
with nonnegative real couplings and no angular offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

def coefficient (q : E → Charge I) (A : E → ℝ) (p : Charge I) : ℝ :=
  ∫ x, re (p x) * angleWeight q A 1 x ∂product I

theorem coefficient_one (q : E → Charge I) (A : E → ℝ) :
    coefficient q A 1 = partition q A 1 := by
  simp [coefficient,re,partition]

theorem imaginary_zero (q : E → Charge I) (A : E → ℝ) (p : Charge I) :
    (∫ x, im (p x) * angleWeight q A 1 x ∂product I) = 0 := by
  have h := integral_inv_eq_self (fun x => im (p x) * angleWeight q A 1 x) (product I)
  have hw (x) : angleWeight q A 1 x⁻¹ = angleWeight q A 1 x := by
    simp [angleWeight,re]
  have he (x) : im (p x⁻¹) = -im (p x) := by simp [im]
  simp only [hw,he,neg_mul,integral_neg] at h
  linarith only [h]

def combined (q : E → Charge I) (A : E → ℝ) (p r : Charge I) :
    C((I → Circle) × (I → Circle),ℝ) :=
  ⟨fun z => re (p z.1 * r z.2) * (angleWeight q A 1 z.1 * angleWeight q A 1 z.2),
    (continuous_re.comp (((map_continuous p).comp continuous_fst).mul
      ((map_continuous r).comp continuous_snd))).mul
      (((continuous_angleWeight _ _ _).comp continuous_fst).mul
        ((continuous_angleWeight _ _ _).comp continuous_snd))⟩

theorem integral_combined (q : E → Charge I) (A : E → ℝ) (p r : Charge I) :
    (∫ x, ∫ y, combined q A p r (x,y) ∂product I ∂product I) =
      coefficient q A p * coefficient q A r := by
  let W := angleWeight q A 1
  have hw : Continuous W := continuous_angleWeight _ _ _
  have hi (x) : (∫ y, combined q A p r (x,y) ∂product I) =
      re (p x) * W x * coefficient q A r := by
    have he (y) : combined q A p r (x,y) =
        re (p x) * W x * (re (r y) * W y) - im (p x) * W x * (im (r y) * W y) := by
      change re (p x * r y) * (W x * W y) = _
      rw [real_mul]
      ring
    have hc (f : Circle → ℝ) (hf : Continuous f) :
        Integrable (fun y => f (r y) * W y) (product I) :=
      ((hf.comp (map_continuous r)).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [he]
    rw [integral_sub ((hc re continuous_re).const_mul _) ((hc im continuous_im).const_mul _),
      integral_const_mul,integral_const_mul,show (∫ y, im (r y) * W y ∂product I) = 0 from
        imaginary_zero q A r,mul_zero,sub_zero]
    rfl
  simp only [hi,integral_mul_const]
  rfl

omit [Fintype I] [Fintype E] in
theorem double_product (p r : Charge I) (x y : I → Circle) :
    re (p (x/y) * r (x*y)) + re (r (x/y) * p (x*y)) =
      2 * realTest (p*r) 1 x * realTest (r/p) 1 y := by
  have he : p (x/y) * r (x*y) = (p x * r x) * (r y / p y) := by
    rw [map_div,map_mul,div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  have hf : r (x/y) * p (x*y) = (p x * r x) / (r y / p y) := by
    rw [map_div,map_mul,div_eq_mul_inv (p x * r x),inv_div,div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  rw [he,hf,real_mul,real_div (p x * r x) (r y / p y),realTest,realTest]
  simp only [ContinuousMap.coe_mk,mul_one]
  change _ = 2 * re (p x * r x) * re (r y / p y)
  ring

theorem gram_entry (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p r : Charge I) :
    ReflectionKernel.integral (product I) 1 (feature q A A 1) (feature q A A 1)
      (realTest (p*r) 1) (realTest (r/p) 1) = coefficient q A p * coefficient q A r := by
  let H := combined q A p r + combined q A r p
  have hi (f g : Charge I) :
      Integrable (combined q A f g) ((product I).prod (product I)) :=
    (combined q A f g).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd := integral_doubleAngles H.continuous
  have he (x y) : H (x/y,x*y) =
      2 * (realTest (p*r) 1 x * realTest (r/p) 1 y *
        Real.exp (1 * ∑ i, feature q A A 1 i x * feature q A A 1 i y)) := by
    have hw := weight_pair q ha (fun _ => le_rfl) 1 x y
    rw [one_mul] at hw
    change re (p (x/y) * r (x*y)) * _ + re (r (x/y) * p (x*y)) * _ = _
    rw [← add_mul,double_product,hw,one_mul]
    ring
  simp only [he,integral_const_mul] at hd
  have hr : (∫ x, ∫ y, H (x,y) ∂product I ∂product I) =
      coefficient q A p * coefficient q A r + coefficient q A r * coefficient q A p := by
    exact (integral_integral_add (hi p r) (hi r p)).trans
      (congrArg₂ (· + ·) (integral_combined q A p r) (integral_combined q A r p))
  rw [hr] at hd
  unfold ReflectionKernel.integral
  linarith only [hd]

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! Two angle systems with different nonnegative couplings. The more
strongly coupled system has aligned boundary, the other may have arbitrary
phases on the interactions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

abbrev Charge (I : Type) := (I → Circle) →ₜ* Circle

variable {I E : Type}

def realTest (q : Charge I) (z : Circle) : C(I → Circle,ℝ) :=
  ⟨fun x => re (q x * z),continuous_re.comp ((map_continuous q).mul continuous_const)⟩

def imagTest (q : Charge I) (z : Circle) : C(I → Circle,ℝ) :=
  ⟨fun x => im (q x * z),continuous_im.comp ((map_continuous q).mul continuous_const)⟩

def feature (q : E → Charge I) (A B : E → ℝ) (z : E → Circle)
    (i : E × Fin 3) : C(I → Circle,ℝ) :=
  ![Real.sqrt (2 * B i.1) • realTest (q i.1) (z i.1),
    Real.sqrt (A i.1 - B i.1) • realTest (q i.1) 1,
    Real.sqrt (A i.1 - B i.1) • imagTest (q i.1) 1] i.2

variable {A B : E → ℝ}

private theorem sqrt_pair {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    Real.sqrt a * x * (Real.sqrt a * y) = a * (x*y) := by
  rw [show Real.sqrt a * x * (Real.sqrt a * y) = Real.sqrt a ^ 2 * (x*y) by ring,
    Real.sq_sqrt ha]

theorem feature_dot (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (z : E → Circle) (e : E) (x y : I → Circle) :
    (∑ j : Fin 3, feature q A B z (e,j) x * feature q A B z (e,j) y) =
      A e * re (q e (x/y)) + B e * re (q e (x*y) * (z e * z e)) := by
  have h2 : feature q A B z (e,2) =
      Real.sqrt (A e - B e) • imagTest (q e) 1 := rfl
  rw [Fin.sum_univ_three,h2]
  simp only [feature,Matrix.cons_val_zero,Matrix.cons_val_one,
    ContinuousMap.smul_apply,realTest,imagTest,ContinuousMap.coe_mk,mul_one,smul_eq_mul]
  have hv := sub_nonneg.mpr (hA e)
  rw [sqrt_pair (mul_nonneg zero_le_two (hB e)),sqrt_pair hv,sqrt_pair hv,
    map_div,map_mul]
  have he := real_add_pair (q e x) (q e y) (z e)
  rw [real_div] at he ⊢
  linear_combination -(B e) * he

variable [Fintype E]

def angleWeight (q : E → Charge I) (A : E → ℝ) (v : E → Circle) (x : I → Circle) : ℝ :=
  Real.exp (∑ e, A e * re (q e x * v e))

theorem continuous_angleWeight (q : E → Charge I) (A : E → ℝ) (v : E → Circle) :
    Continuous (angleWeight q A v) :=
  (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (realTest (q e) (v e)).continuous).rexp

theorem weight_pair (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (z : E → Circle) (x y : I → Circle) :
    angleWeight q A 1 (x/y) * angleWeight q B (z*z) (x*y) =
      Real.exp (∑ i, feature q A B z i x * feature q A B z i y) := by
  rw [angleWeight,angleWeight,← Real.exp_add,Fintype.sum_prod_type]
  simp only [feature_dot q hB hA z,Finset.sum_add_distrib,Pi.one_apply,mul_one,Pi.mul_apply]

theorem insertion_pair (p : Charge I) (w : Circle) (x y : I → Circle) :
    realTest p 1 (x/y) - realTest p (w*w) (x*y) =
      2 * imagTest p w x * imagTest p w y := by
  simp only [realTest,imagTest,ContinuousMap.coe_mk,map_div,map_mul,mul_one]
  exact real_sub_pair _ _ _

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

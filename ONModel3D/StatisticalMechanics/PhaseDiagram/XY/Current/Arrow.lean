module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Series
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Two directed arrows per bond give precisely the XY exponential weight.
The sector sum is the unnormalized Fourier coefficient, including the
partition function as its zero-charge case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {I E : Type}

abbrev Arrow (E : Type) := E × Bool

def direction (q : E → Charge I) (a : Arrow E) : Charge I :=
  if a.2 then q a.1 else (q a.1)⁻¹

def rate (A : E → ℝ) (a : Arrow E) : ℝ := A a.1 / 2

theorem rate_nonneg {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : Arrow E) : 0 ≤ rate A a :=
  div_nonneg (hA _) zero_le_two

theorem arrow_sum (q : E → Charge I) (A : E → ℝ) (e : E) (x : I → Circle) :
    (∑ b : Bool, rate A (e,b) • complexTest (direction q (e,b)) x) =
      ((A e * re (q e x)) : ℂ) := by
  rw [Fintype.sum_bool]
  change (A e / 2) • (q e x : ℂ) + (A e / 2) • (↑((q e x)⁻¹) : ℂ) = _
  rw [← smul_add,Circle.coe_inv_eq_conj,Complex.add_conj,Complex.real_smul,← Complex.ofReal_mul]
  unfold re
  push_cast
  ring

variable [Fintype E]

theorem generating_angle (q : E → Charge I) (A : E → ℝ) (x : I → Circle) :
    generating (direction q) (rate A) x = (angleWeight q A 1 x : ℂ) := by
  have he (F : C(I → Circle,ℂ)) : NormedSpace.exp F x = Complex.exp (F x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous F
  rw [generating,he,ContinuousMap.sum_apply,Fintype.sum_prod_type,angleWeight,Complex.ofReal_exp]
  simp only [ContinuousMap.smul_apply,arrow_sum,Pi.one_apply,mul_one,Complex.ofReal_sum,
    Complex.ofReal_mul]

variable [Fintype I]

theorem insertion_generating (q : E → Charge I) (A : E → ℝ) (p : Charge I) :
    insertion p (generating (direction q) (rate A)) = coefficient q A p := by
  have hi : Integrable (fun x => complexTest p x * generating (direction q) (rate A) x)
      (product I) :=
    ((complexTest p).continuous.mul (generating _ _).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [insertion_apply]
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change (complexTest p x * generating (direction q) (rate A) x).re = _
  simp only [generating_angle,complexTest_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,re]

theorem hasSum_coefficient (q : E → Charge I) (A : E → ℝ) (p : Charge I) :
    HasSum (sector (direction q) (rate A) p) (coefficient q A p) := by
  rw [← insertion_generating]
  exact hasSum_sector _ _ _

theorem hasSum_partition (q : E → Charge I) (A : E → ℝ) :
    HasSum (sector (direction q) (rate A) 1) (partition q A 1) :=
  (coefficient_one q A) ▸ hasSum_coefficient q A 1

def mass (q : E → Charge I) (A : E → ℝ) (p : Charge I) (m : Arrow E → ℕ) : ℝ :=
  sector (direction q) (rate A) p m / partition q A 1

theorem mass_nonneg (q : E → Charge I) {A : E → ℝ} (ha : ∀ e, 0 ≤ A e)
    (p : Charge I) (m : Arrow E → ℕ) : 0 ≤ mass q A p m :=
  div_nonneg (sector_nonneg _ (rate_nonneg ha) _ _) (partition_pos _ _ _).le

theorem hasSum_mass_one (q : E → Charge I) (A : E → ℝ) :
    HasSum (mass q A 1) 1 := by
  have h := (hasSum_partition q A).div_const (partition q A 1)
  rw [div_self (partition_pos _ _ _).ne'] at h
  exact h

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import Mathlib.MeasureTheory.Integral.Pi

/-! The angle variables for a reflection pair consist of a common phase
and an independent relative phase. For the latter, odd powers vanish
separately in each real component, and even powers have positive sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram

abbrev Angles (I : Type) := (I → Circle) × (I → Circle)

abbrev law (I : Type) [Fintype I] : Measure (Angles I) :=
  (XY.product I).prod (XY.product I)

theorem phase_nonneg (m n : ℕ) :
    0 ≤ ∫ z, XY.re z ^ m * XY.im z ^ n ∂XY.uniform := by
  rcases Nat.even_or_odd n with hn | hn
  · rcases Nat.even_or_odd m with hm | hm
    · exact integral_nonneg fun z => mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _)
    · have h := integral_mul_left_eq_self (μ := XY.uniform)
        (fun z : Circle => XY.re z ^ m * XY.im z ^ n) (-1)
      have hr (z : Circle) : XY.re (-1 * z) = -XY.re z := by simp [XY.re,Circle.coe_neg]
      have hi (z : Circle) : XY.im (-1 * z) = -XY.im z := by simp [XY.im,Circle.coe_neg]
      simp only [hr,hi,hm.neg_pow,hn.neg_pow] at h
      simp only [neg_mul,integral_neg] at h
      linarith only [h]
  · have h := integral_inv_eq_self
      (fun z : Circle => XY.re z ^ m * XY.im z ^ n) XY.uniform
    have hr (z : Circle) : XY.re z⁻¹ = XY.re z := by simp [XY.re]
    have hi (z : Circle) : XY.im z⁻¹ = -XY.im z := by simp [XY.im]
    simp only [hr,hi,hn.neg_pow,mul_neg,integral_neg] at h
    linarith only [h]

variable {I : Type} [Fintype I]

def powers (m : I → ℕ) (x : I → ℝ) : ℝ := ∏ i, x i ^ m i

theorem powers_step [DecidableEq I] (m : I → ℕ) (i : I) (x : I → ℝ) :
    powers (Function.update m i (m i + 1)) x = powers m x * x i := by
  unfold powers
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => x j ^ m j) (Finset.mem_univ i),
    Function.update_self,pow_succ,mul_assoc]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

def monomial (m n : I → ℕ) (y : I → Circle) : ℝ :=
  powers m (XY.re ∘ y) * powers n (XY.im ∘ y)

theorem monomial_nonneg (m n : I → ℕ) :
    0 ≤ ∫ y, monomial m n y ∂XY.product I := by
  simp only [monomial,powers,Function.comp_apply,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i z => XY.re z ^ m i * XY.im z ^ n i)]
  exact Finset.prod_nonneg fun i _ => phase_nonneg _ _

def test (p : XY.Charge I) (m n : I → ℕ) (z : Angles I) : ℝ :=
  XY.re (p z.1) * monomial m n z.2

theorem continuous_test (p : XY.Charge I) (m n : I → ℕ) :
    Continuous (test p m n) :=
  (XY.continuous_re.comp ((map_continuous p).comp continuous_fst)).mul
    ((continuous_finsetProd _ fun i _ =>
      (XY.continuous_re.comp ((continuous_apply i).comp continuous_snd)).pow (m i)).mul
    (continuous_finsetProd _ fun i _ =>
      (XY.continuous_im.comp ((continuous_apply i).comp continuous_snd)).pow (n i)))

theorem test_nonneg (p : XY.Charge I) (m n : I → ℕ) :
    0 ≤ ∫ z, test p m n z ∂law I := by
  have hp : 0 ≤ ∫ x, XY.re (p x) ∂XY.product I := by
    simpa [XY.coefficient,XY.angleWeight] using
      XY.coefficient_nonneg (fun _ : Unit => p) (A := fun _ => 0) (fun _ => le_rfl) p
  unfold test law
  rw [integral_prod_mul (fun x => XY.re (p x)) (monomial m n)]
  exact mul_nonneg hp (monomial_nonneg m n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Fold
end

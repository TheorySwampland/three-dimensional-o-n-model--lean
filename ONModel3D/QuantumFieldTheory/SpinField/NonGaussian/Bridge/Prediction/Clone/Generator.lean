module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Site

/-! Split the Gaussian covariance into the independent site
contraction and the scaled interaction. The lifts include the
diagonal interaction terms at finite mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]
open NormedSpace

def lift (π : L → I) (m : ℕ) (h : I → ℂ) (x : L) := h (π x)/(m:ℂ)

def rates (m : ℕ) (J : I → I → ℝ) (i j : I) :=
  (if j = i then (m:ℝ)⁻¹ else 0) + J i j / (m:ℝ)^2

def interaction (π : L → I) (m : ℕ) (J : I → I → ℝ) (x y : L) : ℂ :=
  J (π x) (π y) / (m:ℂ)^2

def generator (π : L → I) (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) : Operator L :=
  field (lift π m h) + kernel (interaction π m J)

def table (π : L → I) (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) : Pair L :=
  gram (fun x y => rates m J (π x) (π y)) (lift π m h)

variable (π : L → I) {m : ℕ} (J : I → I → ℝ) (h : I → ℂ)

theorem expand (hm : 0 < m) :
    table π m J h = exp (generator π m J h) (radial π m) := by
  rw [table,gram,generator,← exp_diagonal π hm,← wick_split]
  congr 1
  funext x y
  simp only [rates,diagonal,interaction,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,apply_ite,Complex.ofReal_inv,Complex.ofReal_zero]

omit [Fintype I] in
theorem front_commute (m : ℕ) (i : I) :
    Commute (front π m i) (generator π m J h) :=
  ((first_first _ _).add_right (first_second _ _)).add_right (first_kernel _ _)

omit [Fintype I] in
theorem back_commute (m : ℕ) (i : I) :
    Commute (back π m i) (generator π m J h) :=
  ((first_second _ _).symm.add_right (second_second _ _)).add_right (second_kernel _ _)

theorem front_lift (m : ℕ) :
    first (lift π m h) = ∑ i, h i • front π m i := by
  apply ContinuousLinearMap.ext
  intro Z
  funext p
  simp only [front,first,sum_apply,smul_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [coefficient,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,lift,div_eq_mul_inv,mul_assoc]

theorem back_lift (m : ℕ) :
    second (lift π m h) = ∑ i, h i • back π m i := by
  apply ContinuousLinearMap.ext
  intro Z
  funext p
  simp only [back,second,sum_apply,smul_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [coefficient,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,lift,div_eq_mul_inv,mul_assoc]

theorem field_eq (m : ℕ) :
    field (lift π m h) =
      (∑ i, conj (h i) • front π m i) + ∑ i, h i • back π m i := by
  rw [field,back_lift,show (fun i => conj (lift π m h i)) =
    lift π m (fun i => conj (h i)) by funext; simp [lift],front_lift]

theorem interaction_eq (m : ℕ) :
    kernel (interaction π m J) = ∑ i, ∑ j, (J i j:ℂ) • (front π m i * back π m j) := by
  apply ContinuousLinearMap.ext
  intro Z
  funext ⟨S,T⟩
  rw [kernel_apply]
  simp only [sum_apply,smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_apply_eq_comp,
    front_apply,back_apply,fiber,Finset.sum_filter,Finset.mul_sum]
  have he {X Y Z : Type} [Fintype X] [Fintype Y] (s : Finset Z) (f : X → Y → Z → ℂ) :
      ∑ i, ∑ j, ∑ x ∈ s, f i j x = ∑ x ∈ s, ∑ i, ∑ j, f i j x := by
    rw [Finset.sum_comm (s := s)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [mul_ite,mul_zero]
  rw [he S]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,interaction]
  ring

theorem apply_generator (m : ℕ) (Z : Pair L) :
    generator π m J h Z =
      ((∑ i, conj (h i) • front π m i Z) + ∑ i, h i • back π m i Z) +
        ∑ i, ∑ j, (J i j:ℂ) • front π m i (back π m j Z) := by
  simp only [generator,field_eq,interaction_eq,add_apply,sum_apply,smul_apply,mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end

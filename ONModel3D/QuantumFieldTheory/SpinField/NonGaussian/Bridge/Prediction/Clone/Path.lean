module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Probe

/-! Group the simple paths by the site of their first clone.
The same-site contraction advances the remaining radius by one mesh
step. Each interaction edge carries the original factor per step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]

def cost (π : L → I) (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) (b : I) (S : Finset L)
    (x : L) : ℝ :=
  path (fun x y => rates m J (π x) (π y)) (fun y => if π y = b then (m:ℝ)⁻¹ else 0)
    (fun T => value T (table π m J h)) S x

def total (π : L → I) (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) (b : I) (S : Finset L)
    (i : I) : ℝ :=
  ∑ x ∈ fiber π S i, cost π m J h b S x

def response (π : L → I) (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) (b : I) (S : Finset L)
    (i : I) : ℝ :=
  total π m J h b S i / ((m:ℝ) * normal m (count π S))

variable (π : L → I) (J : I → I → ℝ) (h : I → ℂ) {m : ℕ} {i : I} {x : L} {S : Finset L}

omit [Fintype L] [DecidableEq L] in
theorem sum_fibers (S : Finset L) (f : L → ℝ) (g : I → ℝ) :
    (∑ i, g i * ∑ y ∈ fiber π S i, f y) = ∑ y ∈ S, g (π y) * f y := by
  simp only [fiber,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem path_charge (hm : 0 < m) (a b : I) (S : Finset L) (u : ℂ) (hu : ‖u‖ = 1) :
    charge (fun x y => rates m J (π x) (π y)) (direction π m a u) (direction π m b u)
      S (table π m J h) = normal m (count π S) * response π m J h b S a := by
  have he (i : I) : modulus (direction π m i u) =
      fun y => if π y = i then (m:ℝ)⁻¹ else 0 := by
    funext y
    by_cases hy : π y = i <;>
      simp [modulus,direction,coefficient,hy,hu]
  rw [charge,he,he,paths,response,total,fiber,Finset.sum_filter]
  have hn := normal_pos hm (count π S)
  calc
    _ = (m:ℝ)⁻¹ * (∑ x ∈ S, if π x = a then cost π m J h b S x else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [ite_mul,zero_mul,mul_ite,mul_zero,cost]
    _ = _ := by field_simp

theorem total_eq (hm : 0 < m) (b : I) (S : Finset L) (i : I) :
    total π m J h b S i =
      (m:ℝ) * normal m (count π S) * response π m J h b S i := by
  rw [response,mul_div_cancel₀ _ (mul_pos (by positivity) (normal_pos hm _)).ne']

def advance (m : ℕ) (J : I → I → ℝ) (b i : I) (Z : ℝ) (u : I → ℝ) :=
  u i + ((if i = b then Z else 0) + ∑ j, J i j * u j) / m

theorem cost_step (hm : 0 < m) (b : I) (hx : x ∈ fiber π S i) :
    cost π m J h b S x = normal m (count π (S.erase x)) *
      advance m J b i (zero (sum J h (seed m (count π (S.erase x)))))
        (response π m J h b (S.erase x)) := by
  obtain ⟨hx,he⟩ := mem_fiber.mp hx
  rw [cost,path_in hx,he,value_eq π J h hm]
  let T := S.erase x
  let f := cost π m J h b T
  have ht : (∑ y ∈ T, rates m J i (π y) * f y) =
      (m:ℝ)⁻¹ * total π m J h b T i +
      (∑ j, J i j * total π m J h b T j) / (m:ℝ)^2 := by
    unfold total
    rw [sum_fibers π T (cost π m J h b T) (J i)]
    simp only [rates,add_mul,Finset.sum_add_distrib,fiber,Finset.sum_filter,
      Finset.mul_sum,Finset.sum_div,div_mul_eq_mul_div,ite_mul,zero_mul,mul_ite,mul_zero,f]
  change _ + (∑ y ∈ T, rates m J i (π y) * f y) = _
  rw [ht]
  simp only [total_eq π J h hm,advance,T,mul_left_comm (J i _) ((m:ℝ) * _),
    ← Finset.mul_sum]
  split <;> field_simp <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Limit

/-! Write the paired sample as a binomial average of two normalized planar moment sequences. The first coefficient is unchanged and the deficit is halved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

def double (f : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (f i * f (n-i))) / (2:ℝ)^n

theorem even_sum (n : ℕ) {F : ℕ → ℝ} (h : ∀ i, F (2*i+1) = 0) :
    (∑ i ∈ Finset.range (2*n+1), F i) = ∑ i ∈ Finset.range (n+1), F (2*i) := by
  let S := (Finset.range (n+1)).image (fun i => 2*i)
  have he : S ⊆ Finset.range (2*n+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  rw [← Finset.sum_subset he]
  · exact Finset.sum_image (fun _ _ _ _ h => by omega)
  intro i hi hm
  by_cases hh : i = 2*(i/2)
  · exact (hm (Finset.mem_image.mpr
      ⟨i/2,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),hh.symm⟩)).elim
  exact (congrArg F (show i = 2*(i/2)+1 by omega)).trans (h _)

theorem entry {i : ℕ} {c f : ℕ → ℝ} (hc : ∀ k, c (2*k) = (-1)^k * (f k / (4^k * k.factorial)))
    (hi : i ≤ n) :
    (n.factorial:ℝ) * (-2:ℝ)^n * (c (2*i) * (-1)^(2*i) * c (2*n-2*i)) =
      (n.choose i:ℝ) * (f i * f (n-i)) / 2^n := by
  have ht : (n.choose i:ℝ) * i.factorial * (n-i).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h : (-1:ℝ)^(2*i) = 1 := by rw [pow_mul]; norm_num
  rw [h,mul_one,← Nat.mul_sub_left_distrib,hc,hc,← ht]
  have h₁ : (-1:ℝ)^i * (-1)^(n-i) = (-1)^n := by rw [← pow_add,Nat.add_sub_of_le hi]
  have h₂ : (4:ℝ)^i * 4^(n-i) = 4^n := by rw [← pow_add,Nat.add_sub_of_le hi]
  have h₃ : (-2:ℝ)^n * 2^n * (-1)^n = 4^n := by rw [← mul_pow,← mul_pow]; norm_num
  field_simp
  linear_combination f i * f (n-i) * (n.choose i:ℝ) *
    ((-2:ℝ)^n * 2^n * h₁ - h₂ + h₃)

theorem paired_eq {c f : ℕ → ℝ}
    (hc : ∀ k, c (2*k) = (-1)^k * (f k / (4^k * k.factorial)))
    (ho : ∀ i, c (2*i+1) = 0) :
    paired c = double f := by
  funext n
  rw [paired,double,even_sum n (F := fun i => c i * (-1)^i * c (2*n-i))
    (fun i => by simp [ho]),Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi =>
    (entry hc (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (div_eq_mul_inv ..)

theorem double_one {f : ℕ → ℝ} (h : f 0 = 1) : double f 1 = f 1 := by
  norm_num [double,h,Finset.sum_range_succ]

theorem double_two {f : ℕ → ℝ} (h : f 0 = 1) : double f 2 = (f 1^2 + f 2)/2 := by
  norm_num [double,h,Finset.sum_range_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end

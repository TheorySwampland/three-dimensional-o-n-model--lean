module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Result

/-! Keep the reciprocal factorial normalization of a labelled pairing. Division in even series corresponds exactly to binomial convolution on the number of chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

def pack (a : ℕ → ℝ) (n : ℕ) :=
  if Even n then (-1:ℝ)^(n/2) * (a (n/2) / (n/2).factorial) else 0

theorem pack_even (a : ℕ → ℝ) (n : ℕ) :
    pack a (2*n) = (-1:ℝ)^n * (a n / n.factorial) := by simp [pack]

theorem pack_odd (a : ℕ → ℝ) (n : ℕ) : pack a (2*n+1) = 0 := by simp [pack]

theorem pack_zero (a : ℕ → ℝ) : pack a 0 = a 0 := by simp [pack]

theorem pack_cont : Continuous pack := by
  apply continuous_pi
  intro n
  unfold pack
  split <;> fun_prop

theorem pack_scale (a : ℕ → ℝ) (s : ℝ) :
    pack (fun j => s * a j) = fun i => s * pack a i := by
  ext n;unfold pack;split <;> ring

theorem powers (a : ℕ → ℝ) : powerSum (pack a) 3 = 2*(a 1 ^ 2 - a 2) := by
  have ho (j) := pack_odd a j
  have he := powerSum_even ho
  rw [powerSum_eq]
  have ht : powerSum (pack a) 1 = 2*a 1 := by
    rw [powerSum_eq,Finset.sum_range_one,he 0]
    norm_num [pack,Nat.factorial]
    ring
  norm_num [Finset.sum_range_succ,ht,show powerSum (pack a) 0 = 0 from he 0,
    show powerSum (pack a) 2 = 0 from he 1]
  norm_num [pack,Nat.factorial,show Even 4 by decide]
  ring

def quotientTerm (a b : ℕ → ℝ) (j : ℕ) :=
  (-1:ℝ)^j * j.factorial * jet (pack a) (pack b) (2*j)

theorem quotientTerm_cont (j : ℕ) :
    Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) => quotientTerm p.1 p.2 j) := by
  exact continuous_const.mul ((jet_cont _).comp
    ((pack_cont.comp continuous_fst).prodMk (pack_cont.comp continuous_snd)))

theorem group_even (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), b i * pack a (2*n-i)) =
      ∑ i ∈ Finset.range n, b (2*i) * pack a (2*(n-i)) := by
  have he (f : ℕ → ℝ) (k : ℕ) : (∑ i ∈ Finset.range (2*k), f i) =
      ∑ i ∈ Finset.range k, (f (2*i) + f (2*i+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]
  rw [he]
  exact Finset.sum_congr rfl fun i hi => by
    have hh := Finset.mem_range.mp hi
    rw [show 2*n-(2*i+1) = 2*(n-i-1)+1 by omega,pack_odd,mul_zero,add_zero,Nat.mul_sub]

theorem quotientTerm_eq (a b : ℕ → ℝ) (n : ℕ) :
    quotientTerm a b n = b n -
      ∑ j ∈ Finset.range n, (n.choose j:ℝ)*quotientTerm a b j * a (n-j) := by
  rw [quotientTerm,jet_eq,pack_even,group_even,mul_sub,Finset.mul_sum]
  congr 1
  · rw [← mul_assoc,mul_right_comm _ _ ((-1:ℝ)^n),← mul_pow,show (-1:ℝ)*(-1) = 1 by norm_num,
      one_pow,one_mul,mul_div_cancel₀ _ (by positivity)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_range.mp hj).le
  have hf : (n.factorial:ℝ) = n.choose j * (j.factorial:ℝ) * (n-j).factorial :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h).symm
  have hs : (-1:ℝ)^n * (-1:ℝ)^(n-j) = (-1:ℝ)^j := by
    conv_lhs => lhs; rw [← Nat.add_sub_of_le h, pow_add]
    rw [mul_assoc,← mul_pow]
    simp
  rw [pack_even,quotientTerm,hf]
  field_simp
  linear_combination (n.choose j:ℝ) * jet (pack a) (pack b) (2*j) * a (n-j) * hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end

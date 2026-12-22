module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Generator

/-! Taylor expansion in external legs and ordinary directed edges.
The coefficient is a function of the two multiplicity vectors, so
the dimension of this series does not change with the number of clones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate

open Wick
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]

abbrev Terms (I : Type) := (I → ℕ) → (I → ℕ) → ℂ

def seed (m : ℕ) (n : I → ℕ) : Terms I := fun p q =>
  if p = q then (falling m n q : ℂ) else 0

def move (J : I → I → ℝ) (h : I → ℂ) (f : Terms I) : Terms I := fun p q =>
  ((∑ i, conj (h i) * f (p+single i) q) + ∑ i, h i * f p (q+single i)) +
    ∑ i, ∑ j, (J i j:ℂ) * f (p+single i) (q+single j)

def series (J : I → I → ℝ) (h : I → ℂ) (f : Terms I) : ℕ → Terms I
  | 0 => f
  | k+1 => move J h (series J h f k)

def sum (J : I → I → ℝ) (h : I → ℂ) (f : Terms I) : Terms I := fun p q =>
  ∑' k : ℕ, (k.factorial:ℂ)⁻¹ * series J h f k p q

variable (π : L → I) (J : I → I → ℝ) (h : I → ℂ) {m : ℕ}

theorem iterate (hm : 0 < m) (S : Finset L) (k : ℕ) (p q : I → ℕ) :
    ((generator π m J h)^k) (marked π m p q) (S,S) =
      (normal m (count π S):ℂ) * series J h (seed m (count π S)) k p q := by
  induction k generalizing p q with
  | zero =>
    rw [pow_zero,one_apply_eq_self,series,marked,seed]
    simp only [add_right_inj,eq_comm (a := q),Complex.ofReal_mul,mul_ite,mul_zero]
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp,apply_generator]
    simp only [map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,front_marked _ hm,back_marked _ hm,ih,series,move,
      Finset.mul_sum,mul_add,mul_left_comm]

def probe (π : L → I) (m : ℕ) (J : I → I → ℝ) (h : I → ℂ) (p q : I → ℕ) : Pair L :=
  exp (generator π m J h) (marked π m p q)

theorem read (hm : 0 < m) (S : Finset L) (p q : I → ℕ) :
    probe π m J h p q (S,S) = (normal m (count π S):ℂ) *
      sum J h (seed m (count π S)) p q := by
  rw [probe,← (exp_entry ..).tsum_eq,sum,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [iterate π J h hm,mul_left_comm]

theorem unmarked (hm : 0 < m) :
    table π m J h = probe π m J h 0 0 := by rw [expand π J h hm,probe,marked_zero]

theorem probe_front (hm : 0 < m) (i : I) (p q : I → ℕ) :
    front π m i (probe π m J h p q) = probe π m J h (p+single i) q := by
  have h₁ := (front_commute π J h m i).exp_right
  rw [probe,← mul_apply_eq_comp,h₁.eq,mul_apply_eq_comp,front_marked π hm,probe]

theorem probe_back (hm : 0 < m) (i : I) (p q : I → ℕ) :
    back π m i (probe π m J h p q) = probe π m J h p (q+single i) := by
  have h₁ := (back_commute π J h m i).exp_right
  rw [probe,← mul_apply_eq_comp,h₁.eq,mul_apply_eq_comp,back_marked π hm,probe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end

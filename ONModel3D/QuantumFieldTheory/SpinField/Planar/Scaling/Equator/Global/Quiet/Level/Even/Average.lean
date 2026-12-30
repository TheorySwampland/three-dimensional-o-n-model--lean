module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Definition
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Expand a power of the real part as an average over the number of positive charges. The binomial coefficients form a probability measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Finset MeasureTheory

def weight (n i : ℕ) : ℝ := (n.choose i : ℝ) / 2^n

def average (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range (n+1), weight n i * f i

theorem average_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i ≤ n, f i ≤ g i) :
    average n f ≤ average n g := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (by unfold weight; positivity)

theorem average_const (n : ℕ) (a : ℝ) : average n (fun _ => a) = a := by
  have h : ∑ i ∈ range (n+1), weight n i = 1 := by
    unfold weight
    rw [← sum_div,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    exact div_self (by positivity)
  rw [average,← sum_mul,h,one_mul]

theorem average_add (n : ℕ) (f g : ℕ → ℝ) :
    average n (fun i => f i + g i) = average n f + average n g := by
  simp only [average,mul_add,sum_add_distrib]

theorem average_mul (n : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    average n (fun i => f i * a) = average n f * a := by
  simp only [average,← mul_assoc,sum_mul]

theorem mul_average (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    average n (fun i => a * f i) = a * average n f := by
  simp only [average,mul_sum,mul_left_comm a]

theorem average_zero (f : ℕ → ℝ) : average 0 f = f 0 := by
  simp [average,weight]

theorem integral_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (n : ℕ)
    (f : ℕ → Ω → ℝ) (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun w => average n (fun i => f i w)) μ ∧
    (∫ w, average n (fun i => f i w) ∂μ) = average n (fun i => ∫ w, f i w ∂μ) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).const_mul (weight n i)),?_⟩
  simp only [average,integral_finsetSum _ (fun i _ => (h i).const_mul (weight n i)),
    integral_const_mul]

def leg (z : ℂ) (n i : ℕ) : ℂ := z^i * starRingEnd ℂ z^(n-i)

private theorem expand (z : ℂ) (n : ℕ) :
    ((z.re^n : ℝ) : ℂ) = ∑ i ∈ range (n+1), (weight n i : ℂ) * leg z n i := by
  have h : (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 := by
    rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
    apply Complex.ext <;> simp [mul_two]
  rw [Complex.ofReal_pow,h,div_pow,add_pow,sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold weight leg
  push_cast
  ring

theorem expand_mul (z w : ℂ) (n m : ℕ) :
    z.re^n * w.re^m = average n fun i => average m fun j => (leg z n i * leg w m j).re := by
  rw [← Complex.ofReal_re (z.re^n * w.re^m),Complex.ofReal_mul,expand,expand]
  unfold average
  rw [sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,Complex.re_ofReal_mul,mul_sum,Complex.re_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  rw [mul_left_comm,Complex.re_ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end

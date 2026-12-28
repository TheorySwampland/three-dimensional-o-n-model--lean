module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Radius
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! Formal conditional quotients and their exact error at a real
likelihood. After clearing the real normalizer only exponential
tails remain, each at the order complementary to its coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset PowerSeries WordJet

variable {Ω : Type*} [Fintype Ω] (q : Law Ω) (L X : Ω → ℝ)

def numerator (t : ℝ) := q.mean fun x => X x * Real.exp (t * L x)

def actual (t : ℝ) := numerator q L X t / normal q L t

def series : PowerSeries ℝ :=
  PowerSeries.mk fun i => q.mean fun x => X x * (L x ^ i / i.factorial)

def partition := series q L 1

def response := series q L X * (partition q L)⁻¹

def value (t : ℝ) (n : ℕ) (f : PowerSeries ℝ) := read n (rescale t f)

def tail (t : ℝ) (n : ℕ) := numerator q L X t - value t n (series q L X)

theorem series_coeff (i : ℕ) :
    coeff i (series q L X) = q.mean (fun x => X x * (L x ^ i / i.factorial)) := coeff_mk _ _

theorem raw_zero : coeff 0 (series q L X) = q.mean X := by
  simp only [series_coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]

theorem partition_unit : coeff 0 (partition q L) = 1 := by
  rw [partition,raw_zero]
  exact q.mean_const _

theorem multiply : response q L X * partition q L = series q L X := by
  have h : constantCoeff (partition q L) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,partition_unit]
    exact one_ne_zero
  rw [response,mul_assoc,mul_comm _ (partition q L),PowerSeries.mul_inv_cancel _ h,mul_one]

theorem response_one : response q L 1 = 1 := by
  change partition q L * (partition q L)⁻¹ = _
  apply PowerSeries.mul_inv_cancel
  rw [← coeff_zero_eq_constantCoeff_apply,partition_unit]
  exact one_ne_zero

theorem recursion (n : ℕ) :
    coeff n (response q L X) = coeff n (series q L X) -
      ∑ i ∈ range n, coeff i (response q L X) * coeff (n-i) (partition q L) := by
  have he := congrArg (coeff n) (multiply q L X)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,partition_unit,mul_one] at he
  rw [← he,add_sub_cancel_left]

theorem zero : coeff 0 (response q L X) = q.mean X := by
  rw [recursion,raw_zero,sum_range_zero,sub_zero]

theorem one : coeff 1 (response q L X) =
    q.mean (fun x => X x * L x) - q.mean X * q.mean L := by
  rw [recursion,sum_range_one,zero,partition]
  simp only [series_coeff,Nat.sub_zero,Nat.factorial_one,Nat.cast_one,pow_one,
    div_one,Pi.one_apply,one_mul]

theorem value_series (t : ℝ) (n : ℕ) :
    value t n (series q L X) =
      q.mean (fun x => X x * ∑ i ∈ range (n+1), (t * L x)^i / i.factorial) := by
  simp only [value,WordJet.read,coeff_rescale,series_coeff,← Law.mean_const_mul,mul_sum]
  rw [← q.mean_sum (range (n+1)) (fun i x => t ^ i * (X x * (L x ^ i / i.factorial)))]
  exact congrArg q.mean (funext fun x => sum_congr rfl fun i _ => by rw [mul_pow]; ring)

theorem tail_eq (t : ℝ) (n : ℕ) :
    tail q L X t n = q.mean (fun x =>
      X x * (Real.exp (t * L x) - ∑ i ∈ range (n+1), (t * L x)^i / i.factorial)) := by
  rw [tail,value_series,numerator,← Law.mean_sub]
  simp only [mul_sub]

theorem value_mul (t : ℝ) (n : ℕ) :
    value t n (series q L X) = ∑ i ∈ range (n+1),
      coeff i (rescale t (response q L X)) * value t (n-i) (partition q L) := by
  rw [← multiply,value,map_mul,read_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  have h := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega]
  rfl

theorem identity (t : ℝ) (n : ℕ) :
    normal q L t * (actual q L X t - value t n (response q L X)) =
      tail q L X t n - ∑ i ∈ range (n+1),
        coeff i (rescale t (response q L X)) * tail q L 1 t (n-i) := by
  have ho : numerator q L 1 t = normal q L t := by
    simp only [numerator,Pi.one_apply,one_mul,normal]
  have hr (k : ℕ) : tail q L 1 t k = normal q L t - value t k (partition q L) := by
    rw [tail,ho,partition]
  rw [mul_sub,actual,mul_div_cancel₀ _ (normal_pos q L t).ne',tail,value_mul]
  simp_rw [hr,mul_sub,sum_sub_distrib,← sum_mul]
  unfold value WordJet.read
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

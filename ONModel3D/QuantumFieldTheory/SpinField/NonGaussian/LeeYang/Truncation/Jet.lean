module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Disk

/-! Finite coefficient division by a normalized ordinary source. Cutting just below a prescribed order leaves its coefficient at the new constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

def jet (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  b n - ∑ i : Fin n, jet a b i.val * a (n-i.val)
termination_by n
decreasing_by exact i.isLt

theorem jet_eq (a b : ℕ → ℝ) (n : ℕ) :
    jet a b n = b n - ∑ i ∈ Finset.range n, jet a b i * a (n-i) := by
  rw [jet,Fin.sum_univ_eq_sum_range (fun i => jet a b i * a (n-i))]

theorem jet_cont (n : ℕ) :
    Continuous (fun y : (ℕ → ℝ) × (ℕ → ℝ) => jet y.1 y.2 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp_rw [jet_eq _ _ n]
    exact ((continuous_apply _).comp continuous_snd).sub
      (continuous_finsetSum _ fun i hi =>
        (ih i (Finset.mem_range.mp hi)).mul ((continuous_apply _).comp continuous_fst))

def cut (p q : ℝ[X]) (n : ℕ) :=
  ∑ i ∈ Finset.range n, C (jet p.coeff q.coeff i) * X^i

def size (a b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, |jet a b i|

theorem size_cont (n : ℕ) :
    Continuous (fun y : (ℕ → ℝ) × (ℕ → ℝ) => size y.1 y.2 n) :=
  continuous_finsetSum _ (fun i _ => (jet_cont i).abs)

theorem coeff_cut (p q : ℝ[X]) (i n : ℕ) :
    (cut p q n * p).coeff i =
      ∑ j ∈ Finset.range n, jet p.coeff q.coeff j * (if j ≤ i then p.coeff (i-j) else 0) := by
  simp only [cut,Finset.sum_mul,finsetSum_coeff,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

theorem remainder (h0 : p.eval 0 = 1) (q : ℝ[X]) (n : ℕ) :
    ∃ u : ℝ[X], q - cut p q n * p = X^n * u ∧ u.coeff 0 = jet p.coeff q.coeff n := by
  have hh (i : ℕ) : (q - cut p q i * p).coeff i = jet p.coeff q.coeff i := by
    rw [coeff_sub,coeff_cut,jet_eq]
    exact congrArg (q.coeff i - ·) (Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left (Finset.mem_range.mp hj).le])
  have hd : X^n ∣ q - cut p q n * p := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    have ht : (cut p q n * p).coeff i = (cut p q (i+1) * p).coeff i := by
      rw [coeff_cut,coeff_cut]
      symm
      apply Finset.sum_subset (Finset.range_mono hi)
      intro j _ hj
      rw [ite_eq_right (fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),mul_zero]
    rw [coeff_sub,ht,coeff_cut,Finset.sum_range_succ,ite_eq_left le_rfl,Nat.sub_self,
      coeff_zero_eq_eval_zero,h0,mul_one,← coeff_cut,← hh,coeff_sub]
    ring
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,hu,?_⟩
  have hv := hh n
  rw [hu,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hv
  exact hv

theorem cut_le (p q : ℝ[X]) (n : ℕ) (hr : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖read (cut p q (n+1)) z‖ ≤ R^n * size p.coeff q.coeff (n+1) := by
  rw [read,cut,map_sum,size,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [map_mul,map_pow,aeval_C,aeval_X,norm_mul,norm_pow,Complex.coe_algebraMap,
    Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hz i).trans (pow_le_pow_right₀ hr
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end

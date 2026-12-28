module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Finite sums of nonnegative coefficients suffice for all radius
estimates. The geometric series has uniformly bounded partial sums
when the input has mass at most one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Finset

abbrev Scalar := PowerSeries ℝ

def Positive (P : Scalar) : Prop := ∀ n, 0 ≤ coeff n P

def mass (P : Scalar) (N : ℕ) : ℝ := ∑ n ∈ range N, coeff n P

def Small (P : Scalar) (B : ℝ) : Prop := ∀ N, mass P N ≤ B

variable {P Q : Scalar} {a b : ℝ} {ι : Type}

theorem Positive.one : Positive 1 := by
  intro n
  rw [coeff_one]
  split <;> simp

theorem Positive.C (ha : 0 ≤ a) : Positive (PowerSeries.C a) := by
  intro n
  rw [coeff_C]
  split <;> simp [ha]

theorem Positive.add (hp : Positive P) (hq : Positive Q) : Positive (P+Q) := by
  intro n
  rw [map_add]
  exact add_nonneg (hp n) (hq n)

theorem Positive.mul (hp : Positive P) (hq : Positive Q) : Positive (P*Q) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)

theorem Positive.pow (hp : Positive P) (n : ℕ) : Positive (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Positive.one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem Positive.sum [Fintype ι] {x : ι → Scalar} (h : ∀ i, Positive (x i)) :
    Positive (∑ i, x i) := by
  intro n
  rw [map_sum]
  exact sum_nonneg fun i _ => h i n

theorem Positive.mass_nonneg (hp : Positive P) (N) : 0 ≤ mass P N :=
  sum_nonneg fun n _ => hp n

theorem Positive.sum_le (hp : Positive P) (hs : Small P a) (s : Finset ℕ) :
    ∑ n ∈ s, coeff n P ≤ a := by
  have ht : s ⊆ range (s.sup id + 1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  exact (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => hp _).trans (hs _)

theorem mass_add (P Q : Scalar) (N) : mass (P+Q) N = mass P N + mass Q N := by
  simp only [mass,map_add,sum_add_distrib]

theorem mass_scale (a : ℝ) (P : Scalar) (N) : mass (C a * P) N = a * mass P N := by
  simp only [mass,coeff_C_mul,Finset.mul_sum]

theorem mass_mul (hp : Positive P) (hq : Positive Q) (N : ℕ) :
    mass (P*Q) N ≤ mass P N * mass Q N := by
  let S := (range N).biUnion antidiagonal
  have hu : Set.PairwiseDisjoint (range N : Set ℕ) antidiagonal := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij
      ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have hs : S ⊆ range N ×ˢ range N := by
    intro d hd
    obtain ⟨n,hn,hd⟩ := mem_biUnion.mp hd
    have := mem_antidiagonal.mp hd
    rw [mem_range] at hn
    rw [mem_product,mem_range,mem_range]
    omega
  calc
    _ = ∑ d ∈ S, coeff d.1 P * coeff d.2 Q := by
      rw [show S = (range N).biUnion antidiagonal from rfl,sum_biUnion hu]
      simp only [mass,coeff_mul]
    _ ≤ ∑ d ∈ range N ×ˢ range N, coeff d.1 P * coeff d.2 Q :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg (hp _) (hq _)
    _ = _ := by rw [mass,mass,sum_product,Finset.sum_mul]; simp only [Finset.mul_sum]

theorem Small.add (h : Small P a) (k : Small Q b) : Small (P+Q) (a+b) :=
  fun N => (mass_add P Q N).trans_le (add_le_add (h N) (k N))

theorem Small.mul (h : Small P a) (k : Small Q b) (hp : Positive P) (hq : Positive Q) :
    Small (P*Q) (a*b) := fun N => (mass_mul hp hq N).trans
      (mul_le_mul (h N) (k N) (hq.mass_nonneg N) ((hp.mass_nonneg N).trans (h N)))

theorem Small.sum [Fintype ι] {x : ι → Scalar} {B : ι → ℝ} (h : ∀ i, Small (x i) (B i)) :
    Small (∑ i, x i) (∑ i, B i) := by
  intro N
  unfold mass
  simp only [map_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => h i N

theorem Small.one : Small 1 1 := by
  intro N
  simp only [mass,coeff_one,sum_ite_eq']
  split <;> simp

def geometric (P : Scalar) := (1-P)⁻¹

theorem relation (h : constantCoeff P = 0) : geometric P = 1 + P * geometric P := by
  have hx : (1-P)*geometric P = 1 := by
    rw [geometric,PowerSeries.mul_inv_cancel _ (by rw [map_sub,map_one,h,sub_zero]; exact one_ne_zero)]
  rw [sub_mul,one_mul] at hx
  exact sub_eq_iff_eq_add.mp hx

theorem positive_geometric (hp : Positive P) (h : constantCoeff P = 0) : Positive (geometric P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [relation h,map_add,coeff_mul]
    refine add_nonneg (Positive.one _) (sum_nonneg fun d hd => ?_)
    by_cases hz : d.1 = 0
    · rw [hz,coeff_zero_eq_constantCoeff_apply,h,zero_mul]
    have := mem_antidiagonal.mp hd
    exact mul_nonneg (hp _) (ih _ (by omega))

theorem small_geometric (hp : Positive P) (h : constantCoeff P = 0) (hs : Small P (1/2)) :
    Small (geometric P) 2 := by
  intro N
  have hr := positive_geometric hp h
  have h1 := congrArg (fun x => mass x N) (relation h)
  change mass (geometric P) N = mass (1 + P * geometric P) N at h1
  rw [mass_add] at h1
  have h2 := (mass_mul hp hr N).trans (mul_le_mul_of_nonneg_right (hs N) (hr.mass_nonneg N))
  linarith [Small.one N]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
end

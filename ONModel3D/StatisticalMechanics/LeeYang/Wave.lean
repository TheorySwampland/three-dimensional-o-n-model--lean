module

public import ONModel3D.StatisticalMechanics.LeeYang.Line

/-! The wave operator and its homogeneous lift in continuity/cone-heat.md,
lines 13–26 and 51–56. The auxiliary variable is indexed by s.
The regularization of the time derivative is controlled by η. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P Q : MvPolynomial ι ℝ}
    {s : ι} {a b e : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

def wave (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ) (P : MvPolynomial ι ℝ) :=
  C (1 + η) * dir b (dir b P) - ∑ i, dir (v i) (dir (v i) P)

def step (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ) (P : MvPolynomial ι ℝ) :=
  -(X s ^ 2) * wave b v η P

def evolve (d : ℕ) (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η τ : ℝ)
    (P : MvPolynomial ι ℝ) :=
  ∑ n ∈ Finset.range (d + 1), C (τ ^ n / n.factorial) * (step s b v η)^[n] P

theorem dir_zero (b : ι → ℝ) : dir b 0 = 0 := by simp [dir]

theorem dir_C_mul (b : ι → ℝ) (t : ℝ) (P : MvPolynomial ι ℝ) :
    dir b (C t * P) = C t * dir b P := by rw [dir_mul,dir_C,zero_mul,zero_add]

theorem step_add (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (P Q : MvPolynomial ι ℝ) : step s b v η (P+Q) = step s b v η P + step s b v η Q := by
  simp only [step,wave,dir_add,mul_add,Finset.sum_add_distrib,add_sub_add_comm]

theorem step_C_mul (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η t : ℝ)
    (P : MvPolynomial ι ℝ) : step s b v η (C t * P) = C t * step s b v η P := by
  simp only [step,wave,dir_C_mul,← Finset.mul_sum,mul_left_comm _ (C t),← mul_sub]

theorem step_zero (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ) :
    step s b v η 0 = 0 := by simp [step,wave,dir_zero]

theorem step_sum {α : Type*} (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (u : Finset α) (g : α → MvPolynomial ι ℝ) :
    step s b v η (∑ i ∈ u, g i) = ∑ i ∈ u, step s b v η (g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [step_zero]
  | @insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,step_add,ih]

theorem wave_homogeneous (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (hP : P.IsHomogeneous d) : (wave b v η P).IsHomogeneous (d-2) := by
  rw [show d-2 = d-1-1 by omega]
  apply IsHomogeneous.sub
  · simpa only [zero_add] using (isHomogeneous_C ι (1+η)).mul
      (dir_homogeneous b (dir_homogeneous b hP))
  · exact IsHomogeneous.sum _ _ _ fun i _ => dir_homogeneous (v i) (dir_homogeneous (v i) hP)

theorem step_homogeneous (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (hd : 2 ≤ d) (hP : P.IsHomogeneous d) : (step s b v η P).IsHomogeneous d := by
  have h := ((isHomogeneous_X ℝ s).pow 2).neg.mul (wave_homogeneous b v η hP)
  rwa [show 1*2 + (d-2) = d by omega] at h

theorem iterate_step_homogeneous (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (n : ℕ) :
    ((step s b v η)^[n] P).IsHomogeneous d := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_homogeneous s b v η hd ih

theorem evolve_homogeneous (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η τ : ℝ)
    (hd : 2 ≤ d) (hP : P.IsHomogeneous d) : (evolve d s b v η τ P).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun n _ => ?_
  simpa only [zero_add] using (isHomogeneous_C ι (τ^n/n.factorial)).mul
    (iterate_step_homogeneous s b v η hd hP n)

theorem evolve_zero (d : ℕ) (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (P : MvPolynomial ι ℝ) : evolve d s b v η 0 P = P := by
  rw [evolve,Finset.sum_range_succ']
  simp

theorem eval_evolve_of_zero (d : ℕ) (b : ι → ℝ) (v : E → ι → ℝ) (η τ : ℝ)
    (P : MvPolynomial ι ℝ) (ha : a s = 0) : eval a (evolve d s b v η τ P) = eval a P := by
  rw [evolve,Finset.sum_range_succ']
  simp [Function.iterate_succ_apply',step,ha]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

module

public import ONModel3D.StatisticalMechanics.LeeYang.Wave

/-! The exponential in continuity/cone-heat.md, lines 18–26 and 51–56,
terminates on each homogeneous input. All directions miss the last
coordinate, so each step contributes a separate factor of −s². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P Q : MvPolynomial ι ℝ}
    {s : ι} {a b e : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

theorem dir_pow (b : ι → ℝ) (P : MvPolynomial ι ℝ) (n : ℕ) :
    dir b (P ^ n) = n * P^(n-1) * dir b P := by
  rw [dir,dir,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pderiv_pow,mul_left_comm]

theorem wave_mul {R : MvPolynomial ι ℝ} (hb : dir b R = 0)
    (hv : ∀ i, dir (v i) R = 0) (η : ℝ) (P : MvPolynomial ι ℝ) :
    wave b v η (R * P) = R * wave b v η P := by
  simp only [wave,dir_mul,hb,hv,zero_mul,zero_add,← Finset.mul_sum,mul_left_comm _ R,
    ← mul_sub]

theorem iterate_step (hb : b s = 0) (hv : ∀ i, v i s = 0) (η : ℝ)
    (P : MvPolynomial ι ℝ) (n : ℕ) :
    (step s b v η)^[n] P = (-(X s ^ 2))^n * (wave b v η)^[n] P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (e : ι → ℝ) (he : e s = 0) : dir e ((-(X s ^ 2))^n) = 0 := by
      have hneg : dir e (-(X s ^ 2)) = 0 := by
        rw [← zero_sub,dir_sub,dir_zero,dir_pow,dir_X,he,map_zero,mul_zero,sub_self]
      rw [dir_pow,hneg,mul_zero]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step,
      wave_mul (h b hb) (fun i => h _ (hv i)),pow_succ' _ n,mul_assoc]

theorem iterate_wave_homogeneous (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (hP : P.IsHomogeneous d) (n : ℕ) :
    ((wave b v η)^[n] P).IsHomogeneous (d-2*n) := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [Function.iterate_succ_apply',show d-2*(n+1) = d-2*n-2 by omega]
    exact wave_homogeneous b v η ih

theorem iterate_wave_zero (b : ι → ℝ) (v : E → ι → ℝ) (η : ℝ)
    (hP : P.IsHomogeneous d) : (wave b v η)^[d+1] P = 0 := by
  have h := (iterate_wave_homogeneous b v η hP d).totalDegree_le
  have h0 := totalDegree_eq_zero_iff_eq_C.mp (show ((wave b v η)^[d] P).totalDegree = 0 by omega)
  rw [Function.iterate_succ_apply',h0]
  simp [wave,dir_C,dir_zero]

theorem iterate_step_zero (hb : b s = 0) (hv : ∀ i, v i s = 0) (η : ℝ)
    (hP : P.IsHomogeneous d) : (step s b v η)^[d+1] P = 0 := by
  rw [iterate_step hb hv,iterate_wave_zero b v η hP,mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

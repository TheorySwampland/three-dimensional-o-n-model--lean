module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gram kernel of the cubic inward readings controls high
finite differences. Its low Taylor coefficients cancel exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Finset Polynomial
open scoped RealInnerProductSpace fwdDiff

def differenceWeight (n j : ℕ) : ℝ := (-1)^(n-j) * n.choose j

theorem difference_mass (n : ℕ) : ∑ j ∈ range (n+1), |differenceWeight n j| = (2:ℝ)^n := by
  simp only [differenceWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

theorem difference_zero (n : ℕ) : |differenceWeight n 0| = 1 := by
  simp [differenceWeight,abs_pow]

theorem difference_moment (t step : ℝ) {n k : ℕ} (hk : k < n) :
    ∑ j ∈ range (n+1), differenceWeight n j * (t+(j:ℝ)*step)^k = 0 := by
  let P : ℝ[X] := (C t + C step * X)^k
  have hdeg : (C t + C step * X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    apply max_le (by simp)
    simpa only [pow_one] using natDegree_C_mul_X_pow_le step 1
  have hp : P.natDegree < n :=
    (natDegree_pow_le_of_le k hdeg).trans_lt (by simpa using hk)
  have hh := congrFun (P.fwdDiff_iter_eq_zero_of_degree_lt hp) (0:ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hh
  simpa [P,differenceWeight,zsmul_eq_mul,nsmul_eq_mul,mul_comm step] using hh

private def coefficient (k : ℕ) : ℝ := (k+5).choose 5
private def polynomialPart (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, coefficient k * x^k
private def seriesTail (n : ℕ) (x : ℝ) : ℝ := ((1-x)^6)⁻¹ - polynomialPart n x

private theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/64) (n : ℕ) :
    |seriesTail n x| ≤ 64*(2*x)^n := by
  let f (k : ℕ) := coefficient k * x^k
  have hS : HasSum f ((1-x)^6)⁻¹ := by
    simpa only [f,coefficient,one_div] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 5 (r := x)
        (by rw [Real.norm_of_nonneg hx]; linarith only [hx']))
  have ht : seriesTail n x = ∑' k, f (k+n) := by
    have hh := hS.summable.sum_add_tsum_nat_add n
    rw [hS.tsum_eq] at hh
    change ((1-x)^6)⁻¹ - ∑ k ∈ range n, f k = _
    linarith only [hh]
  have h₂ : 2*x < 1 := by linarith only [hx']
  have h₂₀ : 0 ≤ 2*x := by positivity
  let g (k : ℕ) := (32*(2*x)^n) * (2*x)^k
  have hg : Summable g := (summable_geometric_of_lt_one h₂₀ h₂).mul_left _
  have hab : ∀ k, f (k+n) ≤ g k := by
    intro k
    have hc : coefficient (k+n) ≤ (2:ℝ)^(k+n+5) := by
      change (((k+n+5).choose 5 : ℕ):ℝ) ≤ (2:ℝ)^(k+n+5)
      exact_mod_cast Nat.choose_le_two_pow (k+n+5) 5
    calc
      _ ≤ (2:ℝ)^(k+n+5) * x^(k+n) := mul_le_mul_of_nonneg_right hc (pow_nonneg hx _)
      _ = g k := by dsimp [g]; simp only [mul_pow,pow_add]; ring
  have hf₀ : 0 ≤ seriesTail n x := by
    rw [ht]
    exact tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  have hh := ((summable_nat_add_iff n).mpr hS.summable).tsum_le_tsum hab hg
  have hinv : (1-2*x)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ (sub_pos.mpr h₂)]
    linarith only [hx']
  rw [abs_of_nonneg hf₀,ht]
  refine hh.trans ?_
  change (∑' k : ℕ, (32*(2*x)^n) * (2*x)^k) ≤ _
  rw [tsum_mul_left,tsum_geometric_of_lt_one h₂₀ h₂]
  exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)

private theorem polynomial_cancel {ι : Type*} (s : Finset ι) {n : ℕ}
    (v c : ι → ℝ) (h : ∀ k < n, ∑ j ∈ s, c j * v j ^ k = 0) (x : ℝ) :
    ∑ j ∈ s, c j * polynomialPart n (x * v j) = 0 := by
  simp_rw [polynomialPart,Finset.mul_sum,mul_pow]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have he : (∑ j ∈ s, c j * (coefficient k * (x^k*v j^k))) =
      coefficient k * x^k * ∑ j ∈ s, c j * v j^k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,h k (Finset.mem_range.mp hk),mul_zero]

/-- Finite-difference cancellation for the positive cubic kernel,
allowing a common prefactor and an arbitrary finite table of
heights. -/
theorem kernel_difference_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (V : ι → E) (c v : ι → ℝ) (n : ℕ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/16)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 2*δ)
    (hc : ∑ j ∈ s, |c j| ≤ (2:ℝ)^n)
    (hcancel : ∀ k < n, ∑ j ∈ s, c j * v j ^ k = 0)
    (hGram : ∀ i ∈ s, ∀ j ∈ s, ⟪V i,V j⟫ = M^2 * ((1 - v i*v j)^6)⁻¹) :
    ‖∑ j ∈ s, c j • V j‖ ≤ 8*M*(8*δ)^n := by
  have hrow i : (∑ j ∈ s, c j * ((1-v i*v j)^6)⁻¹) =
      ∑ j ∈ s, c j * seriesTail n (v i*v j) := by
    simp_rw [seriesTail,mul_sub,Finset.sum_sub_distrib]
    rw [polynomial_cancel s v c hcancel (v i),sub_zero]
  have hnorm : ‖∑ j ∈ s, c j • V j‖^2 =
      M^2 * ∑ i ∈ s, c i * ∑ j ∈ s, c j * seriesTail n (v i*v j) := by
    rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,inner_sum]
    have hh : (∑ j ∈ s, ⟪V i,c j • V j⟫) =
        M^2 * ∑ j ∈ s, c j * ((1-v i*v j)^6)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [real_inner_smul_right,hGram i hi j hj]; ring
    rw [hh,hrow i]
    ring
  have htail i (hi : i ∈ s) j (hj : j ∈ s) :
      |seriesTail n (v i*v j)| ≤ 64*(8*δ^2)^n := by
    have hn : 0 ≤ v i*v j := mul_nonneg (hv i hi).1 (hv j hj).1
    have hle : v i*v j ≤ (2*δ)^2 := by
      rw [pow_two]
      exact mul_le_mul (hv i hi).2 (hv j hj).2 (hv j hj).1 (by positivity)
    have hd : 2*δ ≤ 1/8 := by linarith only [hδ']
    have hb := pow_le_pow_left₀ (show 0 ≤ 2*δ by positivity) hd 2
    have h64 : v i*v j ≤ 1/64 := hle.trans (hb.trans_eq (by norm_num))
    exact (tail_bound hn h64 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [hle]) _) (by positivity))
  have hsum : (∑ i ∈ s, c i * ∑ j ∈ s, c j * seriesTail n (v i*v j)) ≤
      (∑ i ∈ s, |c i|)^2 * (64*(8*δ^2)^n) := by
    let C := 64*(8*δ^2)^n
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| *C := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        calc
          _ ≤ |c i * (c j * seriesTail n (v i*v j))| := le_abs_self _
          _ = (|c i| * |c j|)* |seriesTail n (v i*v j)| := by rw [abs_mul,abs_mul,mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_left (htail i hi j hj) (by positivity)
      _ = _ := by
        change (∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| *C) = (∑ i ∈ s, |c i|)^2*C
        rw [pow_two,Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum,Finset.sum_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hnorm]
  calc
    _ ≤ M^2 * ((∑ i ∈ s, |c i|)^2 * (64*(8*δ^2)^n)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ M^2 * (((2:ℝ)^n)^2 * (64*(8*δ^2)^n)) := by
      gcongr
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    _ ≤ (8*M*(8*δ)^n)^2 := by
      have hp : ((2:ℝ)^2)^n * (8*δ^2)^n ≤ ((8*δ)^2)^n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith only [sq_nonneg δ]) _
      calc
        _ = (64*M^2)*(((2:ℝ)^2)^n * (8*δ^2)^n) := by rw [pow_right_comm (2:ℝ) n 2]; ring
        _ ≤ (64*M^2)*((8*δ)^2)^n := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by rw [← pow_right_comm (8*δ) n 2,mul_pow (8*M) ((8*δ)^n)]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Difference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gram kernel of the inward readings at any energy up to three
controls high finite differences. Its positive Taylor coefficients
are at most those at energy three and the low ones cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Finset Polynomial
open Letter.Packet.Field.Plane.Vertex
open scoped RealInnerProductSpace fwdDiff

def differenceWeight (n j : ℕ) : ℝ := (-1)^(n-j) * n.choose j

private def coefficient (a : ℝ) (k : ℕ) : ℝ := Ring.choose (a+k-1) k

private theorem factorial_coefficient (a : ℝ) (k : ℕ) :
    (k.factorial:ℝ) * coefficient a k = (ascPochhammer ℝ k).eval a := by
  rw [coefficient,← Ring.multichoose_eq,← ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,nsmul_eq_mul]

private theorem poly_order {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 6) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval a ∧ (ascPochhammer ℝ k).eval a ≤ (ascPochhammer ℝ k).eval 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨mul_nonneg ih.1 (add_nonneg ha hk),
      mul_le_mul ih.2 (add_le_add_left ha' _) (add_nonneg ha hk) (ih.1.trans ih.2)⟩

private theorem coefficient_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 6) (k : ℕ) :
    0 ≤ coefficient a k ∧ coefficient a k ≤ (2:ℝ)^(k+5) := by
  have hk : (0:ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  obtain ⟨h₁,h₂⟩ := poly_order ha ha' k
  rw [← factorial_coefficient] at h₁ h₂
  rw [← factorial_coefficient] at h₂
  refine ⟨(mul_nonneg_iff_of_pos_left hk).mp h₁,(le_of_mul_le_mul_left h₂ hk).trans ?_⟩
  have he : (6:ℝ)+k-1 = ((k+5:ℕ):ℝ) := by push_cast; ring
  rw [coefficient,he,Ring.choose_natCast]
  exact_mod_cast Nat.choose_le_two_pow (k+5) k

private def polynomialPart (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, coefficient a k * x^k
private def seriesTail (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((1-x)^a)⁻¹ - polynomialPart a n x

private theorem tail_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 6) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/64) (n : ℕ) :
    |seriesTail a n x| ≤ 64*(2*x)^n := by
  let f (k : ℕ) := coefficient a k * x^k
  have hS : HasSum f ((1-x)^a)⁻¹ := by
    have hb : x ∈ Metric.eball (0:ℝ) 1 := by
      rw [Metric.mem_eball,edist_zero_right,← ofReal_norm,Real.norm_of_nonneg hx]
      exact ENNReal.ofReal_lt_one.mpr (by linarith only [hx'])
    have hh := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hb
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,zero_add,one_div,smul_eq_mul,f,
      coefficient] using hh
  have ht : seriesTail a n x = ∑' k, f (k+n) := by
    have hh := hS.summable.sum_add_tsum_nat_add n
    rw [hS.tsum_eq] at hh
    change ((1-x)^a)⁻¹ - ∑ k ∈ range n, f k = _
    linarith only [hh]
  have h₂ : 2*x < 1 := by linarith only [hx']
  have h₂₀ : 0 ≤ 2*x := by positivity
  let g (k : ℕ) := (32*(2*x)^n) * (2*x)^k
  have hg : Summable g := (summable_geometric_of_lt_one h₂₀ h₂).mul_left _
  have hab : ∀ k, f (k+n) ≤ g k := by
    intro k
    have hc := (coefficient_bound ha ha' (k+n)).2
    calc
      _ ≤ (2:ℝ)^(k+n+5) * x^(k+n) := mul_le_mul_of_nonneg_right hc (pow_nonneg hx _)
      _ = g k := by dsimp [g]; simp only [mul_pow,pow_add]; ring
  have hf₀ : 0 ≤ seriesTail a n x := by
    rw [ht]
    exact tsum_nonneg fun k => mul_nonneg (coefficient_bound ha ha' _).1 (pow_nonneg hx _)
  have hh := ((summable_nat_add_iff n).mpr hS.summable).tsum_le_tsum hab hg
  have hinv : (1-2*x)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ (sub_pos.mpr h₂)]
    linarith only [hx']
  rw [abs_of_nonneg hf₀,ht]
  refine hh.trans ?_
  change (∑' k : ℕ, (32*(2*x)^n) * (2*x)^k) ≤ _
  rw [tsum_mul_left,tsum_geometric_of_lt_one h₂₀ h₂]
  exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)

private theorem polynomial_cancel (a : ℝ) {ι : Type*} (s : Finset ι) {n : ℕ}
    (v c : ι → ℝ) (h : ∀ k < n, ∑ j ∈ s, c j * v j ^ k = 0) (x : ℝ) :
    ∑ j ∈ s, c j * polynomialPart a n (x * v j) = 0 := by
  simp_rw [polynomialPart,Finset.mul_sum,mul_pow]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have he : (∑ j ∈ s, c j * (coefficient a k * (x^k*v j^k))) =
      coefficient a k * x^k * ∑ j ∈ s, c j * v j^k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,h k (Finset.mem_range.mp hk),mul_zero]

/-- Finite-difference cancellation for the positive cubic kernel,
allowing a common prefactor and an arbitrary finite table of
heights. -/
theorem power_difference {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 6) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (V : ι → E) (c v : ι → ℝ) (n : ℕ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/16)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 2*δ)
    (hc : ∑ j ∈ s, |c j| ≤ (2:ℝ)^n)
    (hcancel : ∀ k < n, ∑ j ∈ s, c j * v j ^ k = 0)
    (hGram : ∀ i ∈ s, ∀ j ∈ s, ⟪V i,V j⟫ = M^2 * ((1 - v i*v j)^a)⁻¹) :
    ‖∑ j ∈ s, c j • V j‖ ≤ 8*M*(8*δ)^n := by
  have hrow i : (∑ j ∈ s, c j * ((1-v i*v j)^a)⁻¹) =
      ∑ j ∈ s, c j * seriesTail a n (v i*v j) := by
    simp_rw [seriesTail,mul_sub,Finset.sum_sub_distrib]
    rw [polynomial_cancel a s v c hcancel (v i),sub_zero]
  have hnorm : ‖∑ j ∈ s, c j • V j‖^2 =
      M^2 * ∑ i ∈ s, c i * ∑ j ∈ s, c j * seriesTail a n (v i*v j) := by
    rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,inner_sum]
    have hh : (∑ j ∈ s, ⟪V i,c j • V j⟫) =
        M^2 * ∑ j ∈ s, c j * ((1-v i*v j)^a)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [real_inner_smul_right,hGram i hi j hj]; ring
    rw [hh,hrow i]
    ring
  have htail i (hi : i ∈ s) j (hj : j ∈ s) :
      |seriesTail a n (v i*v j)| ≤ 64*(8*δ^2)^n := by
    have hn : 0 ≤ v i*v j := mul_nonneg (hv i hi).1 (hv j hj).1
    have hle : v i*v j ≤ (2*δ)^2 := by
      rw [pow_two]
      exact mul_le_mul (hv i hi).2 (hv j hj).2 (hv j hj).1 (by positivity)
    have hd : 2*δ ≤ 1/8 := by linarith only [hδ']
    have hb := pow_le_pow_left₀ (show 0 ≤ 2*δ by positivity) hd 2
    have h64 : v i*v j ≤ 1/64 := hle.trans (hb.trans_eq (by norm_num))
    exact (tail_bound ha ha' hn h64 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [hle]) _) (by positivity))
  have hsum : (∑ i ∈ s, c i * ∑ j ∈ s, c j * seriesTail a n (v i*v j)) ≤
      (∑ i ∈ s, |c i|)^2 * (64*(8*δ^2)^n) := by
    let C := 64*(8*δ^2)^n
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| *C := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        calc
          _ ≤ |c i * (c j * seriesTail a n (v i*v j))| := le_abs_self _
          _ = (|c i| * |c j|)* |seriesTail a n (v i*v j)| := by rw [abs_mul,abs_mul,mul_assoc]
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
    _ ≤ (8*M*(8*δ)^n)^2 := by
      have hp : ((2:ℝ)^2)^n * (8*δ^2)^n ≤ ((8*δ)^2)^n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith only [sq_nonneg δ]) _
      calc
        _ = (64*M^2)*(((2:ℝ)^2)^n * (8*δ^2)^n) := by rw [pow_right_comm (2:ℝ) n 2]; ring
        _ ≤ (64*M^2)*((8*δ)^2)^n := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by rw [← pow_right_comm (8*δ) n 2,mul_pow (8*M) ((8*δ)^n)]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
